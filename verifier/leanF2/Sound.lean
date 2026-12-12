import Low
namespace BinaryCover
open scoped Classical

theorem sound (D : Data) {n root : ℕ} (ok : verify D n root [] = true) : Body := by
  let T (p : I) (h : ready p (plan D p) = true) := Classical.choice (terminal h)
  let B (x : Word) (d : Depth) :=
    (∃ j, lowCheck D j = true ∧ Holds x (req (row D j)) ∧ d = lowD (row D j)) ∨
    ∃ p h, (T p h).use x d
  have high {p : I} (h : ready p (plan D p) = true) : 14 ≤ p.val := by
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1.1
  have low {j d} (h : lowCheck D j = true) (e : d = lowD (row D j)) :
      (∀ p : I, 14 ≤ p.val → d p = 0) ∧ Small d ∧ 8 ≤ weight d := by
    subst d
    exact low_ok (both h).1
  refine ⟨B,?_,?_,?_⟩
  · intro x hx
    rcases walk hx ok (by simp [Holds]) with ⟨j,h,ag⟩|⟨p,h,t⟩
    · exact ⟨_,.inl ⟨j,h,ag,rfl⟩⟩
    · obtain ⟨d,hd⟩ := (T p h).get _ t
      exact ⟨_,.inr ⟨p,h,hd⟩⟩
  · rintro x d (⟨j,h,_,e⟩|⟨p,h,t⟩)
    · exact (low h e).2
    · exact ((T p h).good _ _ t).2
  · rintro x y d (⟨j,hj,ax,ej⟩|⟨p,hp,tx⟩) (⟨k,hk,ay,ek⟩|⟨q,hq,ty⟩)
    · have hj' := eq_of_beq (both hj).2
      have hk' := eq_of_beq (both hk).2
      rw [← ej] at hj'
      rw [← ek] at hk'
      have eq := Option.some.inj (hj'.symm.trans hk')
      subst k d
      exact low_agree ax ay
    · have h := (low hj ej).1 q (high hq)
      have a := ((T q hq).good _ _ ty).1.1
      omega
    · have h := (low hk ek).1 p (high hp)
      have a := ((T p hp).good _ _ tx).1.1
      omega
    · have a := ((T p hp).good _ _ tx).1
      have b := ((T q hq).good _ _ ty).1
      have eq : p = q := by
        rcases lt_trichotomy p.val q.val with l|l|l
        · exact ((a.2 q l).symm.trans b.1 |> Nat.zero_ne_one).elim
        · exact Fin.ext l
        · exact ((b.2 p l).symm.trans a.1 |> Nat.zero_ne_one).elim
      subst q
      exact (T p hp).uniq _ _ _ tx ty
end BinaryCover
