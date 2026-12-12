import Close
open Finset
namespace BinaryCover
noncomputable section
open scoped Classical

def Out (B : Word → Depth → Prop) (x : Word) (a : Depth) : Prop :=
  (∃ (g : Good x) (d : Depth), B (short g) d ∧ a = liftD g d) ∨
  (∃ (v : Valid x) (i : I), Bad x i ∧ a = closed x v i)

theorem marked {x : Word} (v : Valid x) (i : I) (j : I) (hj : j = 125 ∨ j = 126) :
    0 < closed x v i j := by
  unfold closed
  have := bounds v
  split
  · omega
  · decide

theorem different {x y : Word} (g : Good x) {d : Depth} (s : Small d)
    (v : Valid y) (i : I) : liftD g d ≠ closed y v i := by
  intro e
  have aux (j : I) (hj : j = 125 ∨ j = 126) (h : d j = 0) : False := by
    have h' := marked v i j hj
    rw [← e] at h'
    simp [liftD,h] at h'
  exact s.2.elim (aux 125 (.inl rfl)) (aux 126 (.inr rfl))

theorem finish (body : Body) :
    ∃ (s : Finset R) (a : R → R), (∀ m ∈ s, m.Monic ∧ 8 ≤ m.natDegree ∧ ∃ d, m = modulus d) ∧
      ∀ f : R, ∃ m ∈ s, m ∣ f - a m := by
  obtain ⟨B,cover,size,agree⟩ := body
  have ex (f : R) : ∃ a, Out B (word f) a := by
    by_cases g : Good (word f)
    · obtain ⟨d,h⟩ := cover _ (short_ok (valid_word f) g)
      exact ⟨_, .inl ⟨g,d,h,rfl⟩⟩
    · unfold Good at g
      push Not at g
      obtain ⟨i,h⟩ := g
      exact ⟨_, .inr ⟨valid_word f,i,h,rfl⟩⟩
  choose D hd using ex
  have sz {x a} (h : Out B x a) : (∀ j, a j ≤ N) ∧ 8 ≤ weight a := by
    rcases h with ⟨g,d,h,rfl⟩|⟨v,i,h,rfl⟩
    · have s := (size _ _ h).1
      refine ⟨fun j => (lifting g s j).2, le_trans (size _ _ h).2 ?_⟩
      apply sum_le_sum
      intro j _
      exact Nat.mul_le_mul_right _ (le_trans (lifting g s j).1.le (min_le_left _ _))
    · have b := bounds v
      constructor
      · intro j
        unfold closed
        split
        · omega
        · split <;> omega
      · have h1 : 8 ≤ closed x v i i * wt i := by
          simp only [closed, if_true]
          exact le_trans (by omega : 8 ≤ level x v) (Nat.le_mul_of_pos_right _ (positive i))
        exact h1.trans (single_le_sum (f := fun j => closed x v i j * wt j)
          (fun _ _ => Nat.zero_le _) (mem_univ i))
  apply realize D N (fun f => (sz (hd f)).1) (fun f => (sz (hd f)).2)
  intro f g e
  have aux {x y a} (u : Out B x a) (v : Out B y a) : Agree x y a := by
    rcases u with ⟨gx,d,h,rfl⟩|⟨vx,i,hi,rfl⟩ <;>
      rcases v with ⟨gy,t,k,eq⟩|⟨vy,j,hj,eq⟩
    · have dt : d = t := by
        funext j
        rw [(lifting gx (size _ _ h).1 j).1, eq, ← (lifting gy (size _ _ k).1 j).1]
      subst t
      exact lift_agree eq (agree _ _ _ h k)
    · exact (different gx (size _ _ h).1 vy j eq).elim
    · exact (different gy (size _ _ k).1 vx i eq.symm).elim
    · exact close_agree hi hj eq
  exact aux (hd f) (e.symm ▸ hd g)

end
end BinaryCover
