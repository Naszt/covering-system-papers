import Rules48
open Std.Sat
namespace Cover48.Cert
open Replay

abbrev Subst := Array (Option Clause)

def eligible (b : Build) : Array Bool := Id.run do
  let mut counts := Array.replicate (b.top+1) 0
  for c in b.rows do
    if let h::_ := c then
      if h < 0 then counts := counts.modify h.natAbs (·+1)
  let mut use := Array.replicate (b.top+1) false
  for (_,g) in b.gates do
    if counts[g]! == 1 then use := use.setIfInBounds g true
  return use

def expandOne (r : Subst) (v : Int) : Clause :=
  if v > 0 then (r[v.natAbs]?.getD none).getD [v] else [v]

def inlineStep (use : Array Bool) (r : Subst) (c : Clause) : Subst :=
  match c with
  | [] => r
  | h::tail =>
    if h < 0 && use[h.natAbs]?.getD false then
      let rhs := tail.flatMap (expandOne r)
      if rhs.length ≤ 12 then r.setIfInBounds h.natAbs (some rhs) else r
    else r

def replacements (b : Build) : Subst :=
  b.rows.foldl (inlineStep (eligible b)) (Array.replicate (b.top+1) none)

def encodeLit (v : Int) := (v.natAbs-1,decide (v>0))

def finalize (r : Subst) (c : Clause) : Option (CNF.Clause Nat) :=
  let row := c.flatMap (expandOne r)
  if (r[(-c.headD 0).toNat]?.getD none).isSome || row.contains 0 then none
  else some (row.map encodeLit)

def compact (b : Build) : CNF Nat :=
  ⟨b.rows.filterMap (finalize (replacements b))⟩

end Cover48.Cert