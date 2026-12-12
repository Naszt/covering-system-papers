import Assembly
import Replay
import Bridge
import Tree48
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

open Std.Sat Std.Tactic.BVDecide
namespace Cover48
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

-- DIMACS identifiers are one-based. CNF.lift restores this offset.
def readCNF (text : String) : CNF Nat := Id.run do
  let mut rows := #[]
  let mut row := []
  let mut n := 0
  let mut sign := true
  let mut header := true
  let mut digit := false
  let bytes := text.toUTF8
  for i in [:bytes.size] do
    let b := bytes[i]!.toNat
    if header then
      if b == 10 then header := false
    else if b == 45 then sign := false
    else if 48 ≤ b && b ≤ 57 then
      n := 10*n+(b-48)
      digit := true
    else if digit then
      if n == 0 then
        rows := rows.push row.reverse
        row := []
      else
        row := (n-1,sign) :: row
      n := 0
      digit := false
      sign := true
  return ⟨rows⟩

def formula := readCNF (include_str "full.cnf")
def proofData := (LRAT.parseLRATProof (include_str "core.lrat").toUTF8).toOption.getD #[]

theorem dimensions : formula.clauses.size = 767006 := by native_decide
theorem replay_checked : Replay.fromTree nodes = formula := by
  apply Replay.ext
  native_decide
#print axioms replay_checked

theorem noMiss : formula.Unsat := by
  apply LRAT.check_sound proofData
  native_decide

theorem integer_cover_of_encoding (e : Encoding formula total) : DistinctCover total :=
  transfer noMiss e

theorem tree_unsat : (Replay.fromTree nodes).Unsat :=
  replay_checked.symm ▸ noMiss

theorem integer_cover_of_body (b : BodyEncoding (Replay.fromTree nodes)) : DistinctCover total :=
  transfer tree_unsat b.close

#print axioms integer_cover_of_body
#print axioms noMiss
#print axioms transfer
#print axioms integer_cover_of_encoding
end Cover48
