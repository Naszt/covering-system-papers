import BodyCRT
namespace Cover48.Body

-- The empty word on q contributes q^0.
def factor (q : Nat) : List Word → Nat
  | [] => 1
  | w::ws => if w.p = q then w.m else factor q ws

theorem factor_insert (q p d k : Nat) (ws : List Word) :
    factor q (insertDigit p d k ws) =
      if p = q then p^(k+1) * factor q ws else factor q ws := by
  induction ws with
  | nil => simp [factor,insertDigit]
  | cons w ws ih =>
    by_cases hp : w.p = p
    · by_cases h : p = q <;> simp [insertDigit,hp,factor,h]
    · by_cases hq : w.p = q
      · have ne : p ≠ q := fun e => hp (hq.trans e.symm)
        simp [insertDigit,hq,factor,ne,Ne.symm ne]
      · simp [insertDigit,hp,hq,factor,ih]

theorem factorization {ws : List Word} (g : Good ws) {q : Nat} (hq : q ∈ alphabet) :
    ∃ k r : Nat, factor q ws = q^k ∧
      volume ws = factor q ws * r ∧ Nat.Coprime r q := by
  induction ws with
  | nil => exact ⟨0,1,by simp [factor],rfl,Nat.coprime_one_left _⟩
  | cons w ws ih =>
    obtain ⟨_,_,hc,⟨k,hk⟩,hn,gt⟩ := g
    by_cases e : w.p = q
    · subst q
      exact ⟨k,volume ws,by simp [factor,hk],by simp [factor,volume],cop_rest gt hq hn⟩
    · obtain ⟨t,r,hp,hv,hr⟩ := ih gt
      refine ⟨t,w.m*r,by simp [factor,e,hp],?_,(hc q hq (Ne.symm e)).mul_left hr⟩
      simp only [volume,factor,if_neg e,hv,Nat.mul_left_comm w.m (factor q ws)]

theorem factor_dvd {xs ys : List Word} (gx : Good xs) (gy : Good ys)
    (h : volume xs ∣ volume ys) {q : Nat} (hq : q ∈ alphabet) :
    factor q xs ∣ factor q ys := by
  obtain ⟨k,r,hk,hx,_⟩ := factorization gx hq
  obtain ⟨_,s,_,hy,hs⟩ := factorization gy hq
  have hc : Nat.Coprime (factor q xs) s := by rw [hk]; exact hs.symm.pow_left _
  apply hc.dvd_of_dvd_mul_right
  rw [← hy]
  exact Nat.dvd_trans (by rw [hx]; exact Nat.dvd_mul_right _ _) h

-- The separated-depth obligation refers only to the exponent profile.
def DepthSeparated : Prop :=
  ∀ i j : Fin bodySize, i ≠ j →
    ∃ q ∈ alphabet, factor q (path i) ≠ factor q (path j)

theorem separated_of_depth (h : DepthSeparated) : Separated := by
  intro i j e
  apply Classical.byContradiction
  intro ne
  obtain ⟨q,hq,neq⟩ := h i j ne
  have gi := (sound i).1
  have gj := (sound j).1
  apply neq
  exact Nat.dvd_antisymm (factor_dvd gi gj (by rw [e]; exact Nat.dvd_refl _) hq)
    (factor_dvd gj gi (by rw [e]; exact Nat.dvd_refl _) hq)

#print axioms separated_of_depth
end Cover48.Body