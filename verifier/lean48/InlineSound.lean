import Inline48
import RuleSound

namespace Cover48.Cert
open Std.Sat Replay Body

def Valid (a : Tags) (t : Tape) (r : Subst) : Prop :=
  ∀ (i : Nat) (c : Clause), r[i]? = some (some c) → Meaning t (a[i]?.getD .one) → Sat a t c

theorem expand_sat {a : Tags} {t : Tape} {r : Subst} {c : Clause}
    (good : Valid a t r) (h : Sat a t c) : Sat a t (c.flatMap (expandOne r)) := by
  obtain ⟨v,m,hv⟩ := h
  have one : Sat a t (expandOne r v) := by
    unfold expandOne
    split
    · next pos =>
      rw [Holds,if_pos pos] at hv
      cases e : r[v.natAbs]? with
      | none => exact ⟨v,by simp,by rw [Holds,if_pos pos]; exact hv⟩
      | some opt =>
        cases opt with
        | none => exact ⟨v,by simp,by rw [Holds,if_pos pos]; exact hv⟩
        | some b => exact good _ _ e hv
    · exact ⟨v,by simp,hv⟩
  obtain ⟨w,hw,yes⟩ := one
  exact ⟨w,List.mem_flatMap.mpr ⟨v,m,hw⟩,yes⟩

theorem step_valid {a : Tags} {t : Tape} {r : Subst} {c : Clause}
    (use : Array Bool) (good : Valid a t r) (h : Sat a t c) :
    Valid a t (inlineStep use r c) := by
  cases c with
  | nil => exact good
  | cons v vs =>
    simp only [inlineStep]
    split <;> try exact good
    next take =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at take
      split <;> try exact good
      intro i row e hv
      rw [Array.getElem?_setIfInBounds] at e
      split at e
      · next eq =>
        subst i
        split at e <;> try contradiction
        have same := Option.some.inj (Option.some.inj e)
        subst row
        apply expand_sat good
        rw [cons,Holds,if_neg (by omega)] at h
        exact h.resolve_left (fun neg => neg hv)
      · exact good _ _ e hv

theorem replacements_valid {a : Tags} {t : Tape} {b : Build}
    (h : ∀ c ∈ b.rows, Sat a t c) : Valid a t (replacements b) := by
  unfold replacements
  apply Array.foldl_induction (fun _ r => Valid a t r)
  · intro i c e
    rw [Array.getElem?_replicate] at e
    split at e <;> simp at e
  · intro i r good
    exact step_valid _ good (h _ (Array.getElem_mem i.isLt))

noncomputable def assignment (a : Tags) (t : Tape) (i : Nat) : Bool := by
  classical
  exact decide (Meaning t (a[i+1]?.getD .one))

theorem encode_true {a : Tags} {t : Tape} {v : Int} (nz : v ≠ 0)
    (h : Holds a t v) : assignment a t (encodeLit v).1 = (encodeLit v).2 := by
  classical
  have e : v.natAbs - 1 + 1 = v.natAbs := by omega
  unfold Holds tag at h
  simp only [encodeLit,assignment]
  split at h
  · next pos =>
    rw [decide_eq_true pos]
    apply decide_eq_true
    rw [e]; exact h
  · next neg =>
    rw [decide_eq_false neg]
    apply decide_eq_false
    rw [e]; exact h

theorem compact_sat {a : Tags} {t : Tape} {b : Build}
    (sat : ∀ c ∈ b.rows, Sat a t c) : (compact b).eval (assignment a t) = true := by
  unfold CNF.eval compact
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro out mem
  obtain ⟨c,hc,e⟩ := Array.mem_filterMap.mp mem
  have yes := expand_sat (replacements_valid sat) (sat c hc)
  simp only [finalize] at e
  split at e <;> try contradiction
  next keep =>
    obtain ⟨v,m,hv⟩ := yes
    have nz : v ≠ 0 := by
      intro eq
      subst v
      simp [m] at keep
    rw [← Option.some.inj e]
    apply List.any_eq_true.mpr
    exact ⟨encodeLit v,List.mem_map_of_mem m,beq_iff_eq.mpr (encode_true nz hv)⟩

theorem compact_from_root {t : Tape} (root : Gate t rootId []) :
    (compact raw).eval (assignment names t) = true := by
  apply compact_sat
  intro c hc
  exact rule_sound root (Array.all_eq_true_iff_forall_mem.mp checked _ hc)

#print axioms compact_from_root
end Cover48.Cert