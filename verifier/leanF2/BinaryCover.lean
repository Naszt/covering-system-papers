import Sound
import Replay
import Finish
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Polynomial.RingDivision

open Polynomial Finset
namespace BinaryCover

theorem body_ok : Body := sound data replay

theorem factor_bound {p : R} (hp : Irreducible p) (d : Depth) (h : p ∣ modulus d) :
    p.natDegree ≤ 9 := by
  have pr := hp.prime
  obtain ⟨i,_,hd⟩ := (pr.dvd_finsetProd_iff (fun i => P i ^ d i)).mp h
  have le := natDegree_le_of_dvd (pr.dvd_of_dvd_pow hd) (mon i).ne_zero
  rw [deg] at le
  exact le.trans (show wt i ≤ 9 from by unfold wt; split_ifs <;> decide)

/-- Section 5.3. The indexing set consists of the moduli themselves, so that
there is only one residue assigned to each modulus. -/
theorem minimum_degree_eight :
    ∃ (s : Finset (Polynomial (ZMod 2))) (a : Polynomial (ZMod 2) → Polynomial (ZMod 2)),
      (∀ m ∈ s, m.Monic ∧ 8 ≤ m.natDegree ∧
        ∀ p, Irreducible p → p ∣ m → p.natDegree ≤ 9) ∧
      (∃ m ∈ s, m.natDegree = 8) ∧
      ∀ f, ∃ m ∈ s, m ∣ f - a m := by
  classical
  obtain ⟨s,a,ok,cover⟩ := finish body_ok
  let t : R := X ^ 8
  have ht : t.natDegree = 8 := by simp [t,natDegree_pow]
  refine ⟨insert t s,a,?_,⟨t,mem_insert_self _ _,ht⟩,?_⟩
  · intro m hm
    rcases mem_insert.mp hm with rfl|h
    · refine ⟨monic_X.pow 8,ht.ge,fun p hp h => ?_⟩
      exact (natDegree_le_of_dvd h (monic_X.pow 8).ne_zero).trans (by rw [ht]; decide)
    · have info := ok m h
      refine ⟨info.1,info.2.1,?_⟩
      intro p hp hd
      obtain ⟨d,eq⟩ := info.2.2
      rw [eq] at hd
      exact factor_bound hp d hd
  · intro f
    obtain ⟨m,hm,h⟩ := cover f
    exact ⟨m,mem_insert_of_mem hm,h⟩
end BinaryCover

#print axioms BinaryCover.minimum_degree_eight
