import Cover48
import System48
import InlineSound
import CompactEq

namespace Cover48
open Body

def TraceEncoding : Prop :=
  ∀ x : Int, 0 ≤ x → (∀ i, ¬Trace (path i) (fun _ => x)) →
    (∀ j, ¬Late (entry j) x) → ∃ a, (Replay.fromTree nodes).eval a = true

theorem integer_cover_of_paths (sep : DepthSeparated) (enc : TraceEncoding) :
    DistinctCover total := by
  apply integer_cover_of_body
  apply Body.instanceOf (separated_of_depth sep)
  intro x hx hm
  apply enc x hx
  intro i t
  exact hm i ((hit_iff i x).mp (trace_hit t))

theorem system_covers (enc : TraceEncoding) : ∀ x : Int, ∃ i, Hit (system i) x := by
  have e : MissImpliesSat (Replay.fromTree nodes) := by
    intro x hx miss
    exact enc x hx (fun i t => miss i ((hit_iff i x).mp (trace_hit t)))
  exact hits_of_encoding tree_unsat (Body.instanceOf body_injective e).close

theorem integer_cover_of_trace (enc : TraceEncoding) : DistinctCover total :=
  ⟨system, system_lower, ⟨_,system_witness⟩, system_injective, system_covers enc⟩

theorem trace_encoding : TraceEncoding := by
  intro x hx miss early
  have h := Cert.compact_from_root (root_gate hx miss early)
  rw [Cert.compact_eq] at h
  exact ⟨_,h⟩

theorem covers_all_integers : ∀ x : Int, ∃ i, Hit (system i) x :=
  system_covers trace_encoding

theorem distinct_cover_48 : DistinctCover total :=
  integer_cover_of_trace trace_encoding

theorem minimum_modulus_48 :
    ∃ r : Fin total → Row,
      (∀ i, 48 ≤ (r i).m) ∧
      (∃ i, (r i).m = 48 ∧ (r i).a = 22) ∧
      (∀ i j, (r i).m = (r j).m → i = j) ∧
      ∀ x : Int, ∃ i, x % ((r i).m : Int) = (r i).a % ((r i).m : Int) :=
  distinct_cover_48

#print axioms trace_encoding
#print axioms covers_all_integers
#print axioms minimum_modulus_48
end Cover48