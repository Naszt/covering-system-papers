import Raw48
namespace Cover48.Cert
open Body Replay
set_option maxHeartbeats 4000000

def rule (a : Tags) (c : Clause) : Bool :=
  match c with
  | [] => false
  | v::vs =>
    if v > 0 then
      match tag a v with
      | .one => true
      | .gate i s => i == rootId && s.isEmpty
      | .exit p j _ => 1 < p && (List.range (p-1)).all (fun d =>
          c.any (fun w => w > 0 && decide (tag a w = .exit p j d)))
      | _ => false
    else
      match tag a v with
      | .gate i s => gateTest a i s vs
      | .cut p j k => vs.any fun w =>
        w > 0 && decide (tag a w = .cut p j (k-1))
      | _ => false

def raw := build nodes
def names := tags raw

theorem checked : raw.rows.all (rule names) = true := by native_decide
#print axioms checked
end Cover48.Cert