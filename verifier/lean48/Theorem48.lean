import Concrete

/-- A finite distinct covering system on the integers with minimum modulus 48.
The statement uses only standard types and divisibility. -/
theorem finite_distinct_cover_48 :
    ∃ n : Nat, ∃ m : Fin n → Nat, ∃ a : Fin n → Int,
      (∀ i, 48 ≤ m i) ∧
      (∃ i, m i = 48 ∧ a i = 22) ∧
      (∀ i j, m i = m j → i = j) ∧
      ∀ x : Int, ∃ i, (m i : Int) ∣ x - a i := by
  obtain ⟨r,lower,witness,distinct,cover⟩ := Cover48.minimum_modulus_48
  refine ⟨Cover48.total, (fun i => (r i).m), (fun i => (r i).a),
    lower, witness, distinct, ?_⟩
  intro x
  obtain ⟨i,h⟩ := cover x
  exact ⟨i, Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)⟩

#print axioms finite_distinct_cover_48