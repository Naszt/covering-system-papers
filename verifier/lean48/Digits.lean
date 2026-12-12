import BodyCRT

namespace Cover48.Body

-- x records the unread part of each prime expansion.
def Reads (ws : List Word) (x : Nat → Int) : Prop :=
  ∀ w ∈ ws, (w.m:Int) ∣ x w.p - (w.a:Int)

theorem reads_iff (ws : List Word) (x : Int) :
    Reads ws (fun _ => x) ↔ Matches ws x := by
  simp only [Reads, Matches, Int.emod_eq_emod_iff_emod_sub_eq_zero,
    Int.dvd_iff_emod_eq_zero]

theorem consume {p d k : Nat} {x y : Nat → Int} {ws : List Word}
    (step : x p = (↑(p^k-1 + d*p^k) : Int) + ↑(p^(k+1)) * y p)
    (rest : ∀ q, q ≠ p → x q = y q)
    (g : Good ws) (h : Reads ws y) : Reads (insertDigit p d k ws) x := by
  induction ws with
  | nil =>
    simp only [Reads,insertDigit,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,and_true]
    exact ⟨y p,by rw [step]; omega⟩
  | cons w ws ih =>
    obtain ⟨_,_,_,_,hn,gt⟩ := g
    simp only [Reads,List.forall_mem_cons] at h
    simp only [insertDigit,Reads]
    split <;> simp only [List.forall_mem_cons]
    · next e =>
      subst p
      constructor
      · obtain ⟨z,hz⟩ := h.1
        refine ⟨z,?_⟩
        rw [step, Int.natCast_add _ (w.p^(k+1)*w.a), Int.natCast_mul (w.p^(k+1)),
          Int.natCast_mul (w.p^(k+1)), Int.mul_assoc, ← hz, Int.mul_sub]
        omega
      · intro u hu
        rw [rest _ (hn u hu)]
        exact h.2 u hu
    · next e =>
      exact ⟨by rw [rest _ e]; exact h.1,ih gt h.2⟩

-- Each step consumes k copies of p-1 and one digit d. The suffix
-- invariant excludes a second word on the same axis after merging.
inductive Trace : List Word → (Nat → Int) → Prop where
  | done (x : Nat → Int) : Trace [] x
  | step {ws : List Word} {x y : Nat → Int} {p d k : Nat}
      (hp : p ∈ alphabet) (hd : d < p)
      (digit : x p = (↑(p^k-1 + d*p^k) : Int) + ↑(p^(k+1)) * y p)
      (rest : ∀ q, q ≠ p → x q = y q) (tail : Trace ws y) :
      Trace (insertDigit p d k ws) x

theorem trace_sound {ws : List Word} {x : Nat → Int} (t : Trace ws x) :
    Good ws ∧ Reads ws x := by
  induction t with
  | done => exact ⟨trivial,by simp [Reads]⟩
  | step hp _ digit rest _ ih =>
    exact ⟨good_insert hp _ _ ih.1, consume digit rest ih.1 ih.2⟩

theorem trace_hit {i : Fin bodySize} {x : Int} (t : Trace (path i) (fun _ => x)) :
    Hit (row i) x :=
  (hit_iff i x).mpr ((reads_iff _ x).mp (trace_sound t).2)

#print axioms trace_hit
end Cover48.Body