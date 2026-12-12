import Axes

open Polynomial Finset
namespace BinaryCover
noncomputable section
abbrev Word := I → ℕ → ℕ
abbrev Depth := I → ℕ
def Valid (x : Word) := ∀ i k, x i k < 2 ^ wt i
def Agree (x y : Word) (d : Depth) := ∀ i k, k < d i → x i k = y i k
def weight (d : Depth) := ∑ i, d i * wt i
def modulus (d : Depth) : R := ∏ i, P i ^ d i

theorem positive (i : I) : 0 < wt i := by
  have : ∀ j : I, 0 < wt j := by native_decide
  exact this i

theorem mono (d : Depth) : (modulus d).Monic :=
  monic_prod_of_monic _ _ (fun i _ => (mon i).pow _)

theorem degree_formula (d : Depth) : (modulus d).natDegree = weight d := by
  unfold modulus weight
  rw [natDegree_prod_of_monic _ _ (fun i _ => (mon i).pow _)]
  simp [natDegree_pow, deg]

theorem reflects {a b : Depth} (h : modulus a ∣ modulus b) (i : I) : a i ≤ b i := by
  have hh : P i ^ a i ∣ modulus b :=
    dvd_trans (dvd_prod_of_mem (fun j => P j ^ a j) (mem_univ i)) h
  unfold modulus at hh
  rw [← mul_prod_erase _ _ (mem_univ i)] at hh
  have co : IsCoprime (P i ^ a i) (∏ j ∈ univ.erase i, P j ^ b j) := by
    apply IsCoprime.prod_right
    intro j hj
    exact (pair (mem_erase.mp hj).1.symm).pow
  have m := natDegree_le_of_dvd (co.dvd_of_dvd_mul_right hh)
    (pow_ne_zero _ (mon i).ne_zero)
  rw [natDegree_pow, natDegree_pow, deg] at m
  exact le_of_mul_le_mul_right m (positive i)

theorem distinct : Function.Injective modulus := fun _ _ h =>
  funext fun i => le_antisymm (reflects (dvd_of_eq h) i) (reflects (dvd_of_eq h.symm) i)

def enc (i : I) : (Fin (wt i) → ZMod 2) ≃ Fin (2 ^ wt i) :=
  Fintype.equivFinOfCardEq (by simp [ZMod.card])

def first (i : I) (f : R) :=
  (enc i fun k => (f %ₘ P i).coeff k.val).val

def stream (i : I) (f : R) : ℕ → ℕ
  | 0 => first i f
  | n+1 => stream i (f /ₘ P i) n

def word (f : R) : Word := fun i => stream i f

theorem valid_word (f : R) : Valid (word f) := by
  intro i n
  induction n generalizing f with
  | zero => exact (enc i _).isLt
  | succ n ih => exact ih (f /ₘ P i)

theorem rem_eq (i : I) {f g : R} (h : first i f = first i g) :
    f %ₘ P i = g %ₘ P i := by
  have lt (p : R) : (p %ₘ P i).natDegree < wt i := by
    rw [← deg]
    apply natDegree_modByMonic_lt _ (mon i)
    intro e
    have q := deg i
    rw [e, natDegree_one] at q
    exact (positive i).ne q
  ext n
  by_cases hn : n < wt i
  · unfold first at h
    exact congrFun ((enc i).injective (Fin.ext h)) ⟨n,hn⟩
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (lt f) (le_of_not_gt hn)),
        coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (lt g) (le_of_not_gt hn))]

theorem prime_dvd (i : I) (n : ℕ) {f g : R}
    (h : ∀ k < n, stream i f k = stream i g k) : P i ^ n ∣ f - g := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih (f := f /ₘ P i) (g := g /ₘ P i)
      (fun k hk => h (k+1) (Nat.succ_lt_succ hk))
    refine ⟨z, ?_⟩
    rw [pow_succ', mul_assoc, ← hz, mul_sub]
    have eq := rem_eq i (f := f) (g := g) (h 0 (Nat.zero_lt_succ n))
    have hf := modByMonic_add_div f (P i)
    rw [eq] at hf
    have k := add_sub_add_left_eq_sub (P i * (f /ₘ P i)) (P i * (g /ₘ P i)) (g %ₘ P i)
    rw [hf, modByMonic_add_div] at k
    exact k

theorem divides {f g : R} {d : Depth} (h : Agree (word f) (word g) d) :
    modulus d ∣ f - g := by
  apply Fintype.prod_dvd_of_coprime
  · exact fun _ _ ne => (pair ne).pow
  · exact fun i => prime_dvd i _ (h i)

-- A finite range of addresses suffices. Choose a representative in each nonempty fibre.
theorem realize (D : R → Depth) (bound : ℕ) (hb : ∀ f i, D f i ≤ bound)
    (hw : ∀ f, 8 ≤ weight (D f))
    (ha : ∀ f g, D f = D g → Agree (word f) (word g) (D f)) :
    ∃ (s : Finset R) (a : R → R), (∀ m ∈ s, m.Monic ∧ 8 ≤ m.natDegree ∧ ∃ d, m = modulus d) ∧
      ∀ f : R, ∃ m ∈ s, m ∣ f - a m := by
  classical
  let idx (f : R) : I → Fin (bound+1) := fun i => ⟨D f i, Nat.lt_succ_of_le (hb f i)⟩
  let M (t : I → Fin (bound+1)) := modulus (fun i => (t i).val)
  let s := (univ.image M).filter (fun m => ∃ f, modulus (D f) = m)
  have hs : ∀ m ∈ s, ∃ f, modulus (D f) = m := fun _ h => (mem_filter.mp h).2
  let a (m : R) := if h : m ∈ s then (hs m h).choose else 0
  refine ⟨s, a, ?_, ?_⟩
  · intro m hm
    obtain ⟨f,rfl⟩ := hs m hm
    exact ⟨mono _, (degree_formula _).symm ▸ hw f, D f, rfl⟩
  · intro f
    have h : modulus (D f) ∈ s := mem_filter.mpr
      ⟨mem_image.mpr ⟨idx f, mem_univ _, rfl⟩, f, rfl⟩
    refine ⟨_, h, divides (ha _ _ (distinct ?_))⟩
    unfold a
    rw [dif_pos h, (hs _ h).choose_spec]

end
end BinaryCover
