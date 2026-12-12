import Close
open Finset
namespace BinaryCover
open scoped Classical

def width (i : I) := 2 ^ wt i - 1
def More (n : ℕ) (i : I) (l : ℕ) := n * (l + 1) + n / width i
def loss (n : ℕ) (b : List ℕ) (i : I) (_l : ℕ) :=
  if wt i = 1 then n :: b else b

structure Pool (A : Word → Prop) (S : List I) (n : ℕ) (b : List ℕ) where
  use : Word → ℕ → Depth → Prop
  get : ∀ x, A x → ∀ j < n, ∃ d, use x j d
  good : ∀ x j d, use x j d → A x ∧ j < n ∧
    (∀ p, d p ≤ cut p + 1) ∧ (∀ p, p ∉ S → d p = 0) ∧
    (weight d = 0 → j = 0) ∧ (weight d ≤ 1 → j ∈ b)
  uniq : ∀ x y j k d, use x j d → use y k d → j = k ∧ Agree x y d

def emptyPool (A : Word → Prop) : Pool A [] 1 [0] where
  use x j d := A x ∧ j = 0 ∧ d = (fun _ => 0)
  get x h j hj := ⟨_,h,by omega,rfl⟩
  good x j d h := by rcases h with ⟨h,rfl,rfl⟩; simp [h]
  uniq x y j k d h g := by
    rcases h with ⟨_,rfl,rfl⟩
    simp [g.2.1, Agree]

def Exit (x : Word) (i : I) (l t : ℕ) :=
  l ≤ t ∧ t ≤ cut i ∧ x i t < width i ∧ ∀ k, l ≤ k → k < t → x i k = width i

theorem canExit {x : Word} (h : Profile x) (i : I) {l : ℕ} (hl : l ≤ cut i) :
    ∃ t, Exit x i l t := by
  have he : ∃ t, l ≤ t ∧ x i t < width i :=
    ⟨cut i,hl,by unfold width; have := h.2 i; omega⟩
  obtain ⟨a,b⟩ := Nat.find_spec he
  refine ⟨Nat.find he,a,Nat.find_min' he ⟨hl,?_⟩,b,?_⟩
  · unfold width; have := h.2 i; omega
  · intro k le lt
    have := h.1 i k
    have hn : ¬ x i k < width i := fun r => Nat.find_min he lt ⟨le,r⟩
    unfold width at *
    omega

def Put (d : Depth) (i : I) (a : ℕ) : Depth := fun p => if p = i then a else d p

theorem put_weight {d : Depth} {i : I} (hz : d i = 0) (a : ℕ) :
    weight (Put d i a) = weight d + a * wt i := by
  unfold weight
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => d j * wt j) (mem_univ i)]
  simp only [Put, if_true, hz, zero_mul, zero_add]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun j hj => by rw [if_neg (mem_erase.mp hj).1]

-- Record the output slot j, the old slot k and the new depth a.
inductive Step (n : ℕ) (i : I) (l : ℕ) (x : Word) : ℕ → ℕ → ℕ → Prop
  | direct (a k : ℕ) (ha : a ≤ l) (hk : k < n) :
      Step n i l x (n*a+k) k a
  | group (u t : ℕ) (hu : u < n / width i) (ht : Exit x i l t) :
      Step n i l x (n*(l+1)+u) (width i*u + x i t) (t+1)

theorem takeStep {x : Word} (h : Profile x) {n : ℕ} (hn : 0 < n) (i : I)
    {l : ℕ} (hl : l ≤ cut i) (j : ℕ) (hj : j < More n i l) :
    ∃ k a, Step n i l x j k a ∧ k < n := by
  unfold More at hj
  by_cases e : j < n * (l+1)
  · have hd : j / n < l+1 := (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [Nat.mul_comm])
    refine ⟨j%n,j/n,?_,Nat.mod_lt _ hn⟩
    have hh := Step.direct (n:=n) (i:=i) (l:=l) (x:=x) (j/n) (j%n) (by omega) (Nat.mod_lt _ hn)
    rwa [Nat.div_add_mod] at hh
  obtain ⟨t,ht⟩ := canExit h i hl
  let u := j - n*(l+1)
  have hu : u < n / width i := by unfold u; omega
  refine ⟨width i*u + x i t,t+1,?_,?_⟩
  · have hh := Step.group u t hu ht
    rw [show n*(l+1)+u = j by unfold u; omega] at hh
    exact hh
  · have z := ht.2.2.1
    have w : width i * (u+1) ≤ n := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega : 0 < width i)).mp hu
    rw [Nat.mul_succ] at w
    omega

theorem stepUnique {x y : Word} {i : I} {l n j k m a : ℕ}
    (hx : Step n i l x j k a) (hy : Step n i l y m k a)
    (same : ∀ t < l, x i t = y i t) : j = m ∧ ∀ t < a, x i t = y i t := by
  cases hx with
  | direct a k ha hk =>
    cases hy with
    | direct => exact ⟨rfl, fun t ht => same t (by omega)⟩
    | group u t hu ht => have := ht.1; omega
  | group u t hu ht =>
    generalize ek : width i*u + x i t = r at hy
    cases hy with
    | direct => have := ht.1; omega
    | group v s hv hs =>
      have ex := ht.2.2.1
      have ey := hs.2.2.1
      have uv : u = v := by
        rcases lt_trichotomy u v with a|a|a
        · have b := Nat.mul_le_mul_left (width i) (show u+1 ≤ v from a)
          rw [Nat.mul_succ] at b
          omega
        · exact a
        · have b := Nat.mul_le_mul_left (width i) (show v+1 ≤ u from a)
          rw [Nat.mul_succ] at b
          omega
      subst v
      refine ⟨rfl, fun r hr => ?_⟩
      by_cases b : r < l
      · exact same r b
      by_cases c : r = t
      · subst r; omega
      rw [ht.2.2.2 r (by omega) (by omega), hs.2.2.2 r (by omega) (by omega)]


theorem stepBounds {x : Word} {i : I} {l n j k a w : ℕ} {b : List ℕ}
    (s : Step n i l x j k a) (hl : l ≤ cut i) (h0 : w = 0 → k = 0)
    (h1 : w ≤ 1 → k ∈ b) :
    j < More n i l ∧ a ≤ cut i + 1 ∧ (w+a*wt i = 0 → j = 0) ∧
    (w+a*wt i ≤ 1 → j ∈ loss n b i l) := by
  have hp := positive i
  unfold More loss
  cases s with
  | direct a k ha hk =>
    have z := Nat.mul_le_mul_left n ha
    have hd := Nat.zero_le (n / width i)
    rw [Nat.mul_succ n l]
    refine ⟨by omega,by omega,?_,?_⟩
    · intro h
      have he : a = 0 := by
        by_contra e
        have := Nat.mul_pos (Nat.pos_of_ne_zero e) hp
        omega
      simp [he,h0 (by omega)]
    · intro h
      have hh : a ≤ a*wt i := Nat.le_mul_of_pos_right _ hp
      by_cases ha' : a = 0
      · simp only [ha', mul_zero, zero_add]
        split
        · exact List.mem_cons_of_mem _ (h1 (by omega))
        · exact h1 (by omega)
      have he : wt i ≤ a*wt i := Nat.le_mul_of_pos_left _ (by omega)
      rw [show a = 1 by omega, Nat.mul_one, h0 (by omega), if_pos (by omega)]
      simp
  | group u t hu ht =>
    have q := ht.1
    have r := ht.2.1
    have ht' : t+1 ≤ (t+1)*wt i := Nat.le_mul_of_pos_right _ hp
    have he : wt i ≤ (t+1)*wt i := Nat.le_mul_of_pos_left _ (by omega)
    have h := Nat.div_le_self n (width i)
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro hh
    have hk := h0 (by omega)
    have z := ht.2.2.1
    have zu : u = 0 := by
      have := Nat.le_mul_of_pos_left u (by omega : 0 < width i)
      omega
    rw [if_pos (by omega), show l = 0 by omega, Nat.mul_one, zu]
    simp

def extend {A S n b} (T : Pool A S n b) (h : ∀ x, A x → Profile x)
    (hn : 0 < n) (i : I) (fresh : i ∉ S) (l : ℕ) (hl : l ≤ cut i)
    (same : ∀ x y, A x → A y → ∀ k < l, x i k = y i k) :
    Pool A (i::S) (More n i l) (loss n b i l) where
  use x j e := ∃ k a d, T.use x k d ∧ Step n i l x j k a ∧ e = Put d i a
  get x hx j hj := by
    obtain ⟨k,a,s,hk⟩ := takeStep (h x hx) hn i hl j hj
    obtain ⟨d,t⟩ := T.get x hx k hk
    exact ⟨_,k,a,d,t,s,rfl⟩
  good x j d u := by
    obtain ⟨k,a,e,t,s,rfl⟩ := u
    obtain ⟨hx,_,sz,supp,h0,h1⟩ := T.good _ _ _ t
    obtain ⟨hj,ha,z,w⟩ := stepBounds s hl h0 h1
    rw [put_weight (supp i fresh)]
    refine ⟨hx,hj,?_,?_,z,w⟩
    · intro p
      unfold Put
      split
      · subst p; exact ha
      · exact sz p
    · intro p hp
      simp only [List.mem_cons, not_or] at hp
      simp [Put,hp.1,supp p hp.2]
  uniq x y j m d u v := by
    obtain ⟨k,a,e,t,s,rfl⟩ := u
    obtain ⟨k',a',e',t',s',eq⟩ := v
    obtain ⟨hx,_,_,su,_⟩ := T.good _ _ _ t
    obtain ⟨hy,_,_,su',_⟩ := T.good _ _ _ t'
    have ea : a = a' := by simpa [Put] using congrFun eq i
    have ee : e = e' := by
      funext p
      by_cases hp : p = i
      · subst p; rw [su i fresh, su' i fresh]
      · simpa [Put,hp] using congrFun eq p
    subst a' e'
    obtain ⟨rfl,ag⟩ := T.uniq _ _ _ _ _ t t'
    obtain ⟨rfl,atI⟩ := stepUnique s s' (same _ _ hx hy)
    refine ⟨rfl, fun p r hr => ?_⟩
    unfold Put at hr
    split at hr
    · subst p; exact atI r hr
    · exact ag p r hr

end BinaryCover
