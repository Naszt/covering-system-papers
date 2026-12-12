import Bank
namespace BinaryCover
abbrev Cell := List (I × List ℕ)
abbrev Fact := I × ℕ × ℕ
def Holds (x : Word) (c : List Fact) := ∀ f ∈ c, x f.1 f.2.1 = f.2.2
def req (c : Cell) : List Fact := c.flatMap fun (i,w) =>
  (List.range w.length).map fun k => (i,k,w[k]?.getD 0)
def Target (c : Cell) (x : Word) := Profile x ∧ Holds x (req c)

theorem fixedPrefix {c : Cell} {x : Word} (h : Holds x (req c))
    {i : I} {w : List ℕ} (hw : (i,w) ∈ c) {k : ℕ} (hk : k < w.length) :
    x i k = w[k]?.getD 0 :=
  h (i,k,w[k]?.getD 0) (List.mem_flatMap.mpr ⟨(i,w),hw,
    List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩⟩)

def size : Cell → ℕ
  | [] => 1
  | (i,w)::c => More (size c) i w.length
def bad : Cell → List ℕ
  | [] => [0]
  | (i,w)::c => loss (size c) (bad c) i w.length
def legal : Cell → Bool
  | [] => true
  | (i,w)::c => decide (w.length ≤ cut i) && !(c.map Prod.fst).contains i &&
      decide (0 < size c) && legal c

theorem build {A : Word → Prop} (hp : ∀ x, A x → Profile x) (c : Cell)
    (hc : legal c = true) (ha : ∀ x, A x → Holds x (req c)) :
    Nonempty (Pool A (c.map Prod.fst) (size c) (bad c)) := by
  induction c with
  | nil => exact ⟨emptyPool A⟩
  | cons a c ih =>
    obtain ⟨i,w⟩ := a
    simp [legal] at hc
    obtain ⟨⟨⟨l,fr⟩,n⟩,ok⟩ := hc
    obtain ⟨T⟩ := ih ok (fun x h f hf => ha x h f (by
      simp only [req,List.flatMap_cons,List.mem_append]; exact .inr hf))
    refine ⟨extend T hp n i ?_ w.length l ?_⟩
    · simpa using fr
    · intro x y hx hy k hk
      exact (fixedPrefix (ha x hx) List.mem_cons_self hk).trans
        (fixedPrefix (ha y hy) List.mem_cons_self hk).symm

def slot (p : I) (j : ℕ) :=
  if wt p = 6 then
    if p.val = 22 then j + 6 else if j < 2 then j+2 else j+3
  else if wt p = 7 then j+1 else j

theorem slot_inj (p : I) : Function.Injective (slot p) := by
  intro j k e
  unfold slot at e
  split_ifs at e <;> omega

def ready (p : I) (c : Cell) :=
  decide (14 ≤ p.val) && legal c && c.all (fun a => decide (a.1.val < p.val ∧ wt a.1 < 9)) &&
  (List.range (width p)).all fun j =>
    decide (slot p j < size c) &&
    decide (8 ≤ wt p ∨ (7 ≤ wt p ∧ 0 < slot p j) ∨
      (6 ≤ wt p ∧ slot p j ∉ bad c))

def Top (p : I) (d : Depth) := d p = 1 ∧ ∀ i, p.val < i.val → d i = 0

structure Terminal (p : I) (c : Cell) where
  use : Word → Depth → Prop
  get : ∀ x, Target c x → ∃ d, use x d
  good : ∀ x d, use x d → Top p d ∧ Small d ∧ 8 ≤ weight d
  uniq : ∀ x y d, use x d → use y d → Agree x y d

theorem terminal {p : I} {c : Cell} (h : ready p c = true) : Nonempty (Terminal p c) := by
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨lo,l⟩,ord⟩,slots⟩ := h
  obtain ⟨T⟩ := build (A:=Target c) (fun _ hx => hx.1) c l (fun _ hx => hx.2)
  have spec {i} (hi : i ∈ c.map Prod.fst) : i.val < p.val ∧ wt i < 9 := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    exact ord a ha
  have fr : p ∉ c.map Prod.fst := fun hp => (Nat.lt_irrefl _) (spec hp).1
  have zero : cut p = 0 := by unfold cut; split_ifs <;> omega
  have letter {x} (hx : Target c x) : x p 0 < width p := by
    have z := hx.1.2 p
    rw [zero] at z
    unfold width
    omega
  refine ⟨⟨fun x e => ∃ d, T.use x (slot p (x p 0)) d ∧ e = Put d p 1, ?_, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨d,hd⟩ := T.get x hx _ (slots _ (letter hx)).1
    exact ⟨_,d,hd,rfl⟩
  · rintro x _ ⟨d,hd,rfl⟩
    obtain ⟨hx,_,bd,supp,h0,h1⟩ := T.good _ _ _ hd
    refine ⟨⟨by simp [Put],?_⟩,⟨?_,?_⟩,?_⟩
    · intro i lt
      have ne : i ≠ p := by intro e; subst i; omega
      have hni : i ∉ c.map Prod.fst := fun hh => (Nat.not_lt_of_ge lt.le) (spec hh).1
      simp [Put,ne,supp i hni]
    · intro i
      unfold Put
      split
      · omega
      · exact bd i
    · have last (i : I) (hi : wt i = 9) (e : i ≠ p) : Put d p 1 i = 0 := by
        have ni : i ∉ c.map Prod.fst := fun hm => (spec hm).2.ne hi
        simp [Put,e,supp i ni]
      by_cases e : (125 : I) = p
      · exact Or.inr (last 126 (by decide) (by rw [← e]; decide))
      · exact Or.inl (last 125 (by decide) e)
    · rw [put_weight (supp _ fr),one_mul]
      rcases (slots _ (letter hx)).2 with a|a|a
      · omega
      · omega
      · have hh : ¬weight d ≤ 1 := fun u => a.2 (h1 u)
        omega
  · rintro x y _ ⟨a,ha,rfl⟩ ⟨b,hb,e⟩
    have ab : a = b := by
      funext i
      by_cases hi : i = p
      · subst i; rw [(T.good _ _ _ ha).2.2.2.1 _ fr, (T.good _ _ _ hb).2.2.2.1 _ fr]
      · simpa [Put,hi] using congrFun e i
    subst b
    obtain ⟨eq,ag⟩ := T.uniq _ _ _ _ _ ha hb
    intro i k hk
    unfold Put at hk
    split at hk
    · subst i
      rw [show k = 0 by omega]
      exact slot_inj p eq
    · exact ag i k hk
end BinaryCover
