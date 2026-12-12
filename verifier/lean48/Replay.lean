import Tree48
import Std.Sat.CNF.Basic

namespace Cover48.Replay
open Std.Sat
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

-- Bit p records whether a cursor can be read in this subtree.
def supports (ns : Array Node) : Array Nat := Id.run do
  let mut acc : Array Nat := #[]
  for n in ns do
    let mut bits := if n.p == 0 then 0 else 1 <<< n.p
    for (_,c) in n.edges do bits := bits ||| acc[c]!
    acc := acc.push bits
  return acc

abbrev Pos := List (Nat × Nat × Nat)
abbrev Clause := List Int
structure Build where
  top : Nat := 1
  rows : Array Clause := #[[1]]
  gates : Std.HashMap (Nat × Pos) Nat := {}
  exits : Std.HashMap (Nat × Nat) (Array Nat) := {}
  cuts : Std.HashMap (Nat × Nat × Nat) Nat := {}

abbrev M := StateM Build

def getTheField {α : Type} (f : Build → α) : M α := do return f (← get)

def emit (row : Clause) : M Unit :=
  modify fun b => {b with rows := b.rows.push row}

def fresh : M Nat := do
  let v ← getTheField (·.top + 1)
  modify fun b => {b with top := v}
  return v

def cut (p j k : Nat) : M Nat := do
  if let some v ← getTheField (·.cuts[(p,j,k)]?) then return v
  let v ← fresh
  modify fun b => {b with cuts := b.cuts.insert (p,j,k) v}
  match k with
  | 0 => pure ()
  | k'+1 =>
    let prev ← cut p j k'
    emit [-(v : Int),prev]
  return v

def digits (p j : Nat) : M (Array Nat) := do
  if p == 2 then return #[1]
  if let some a ← getTheField (·.exits[(p,j)]?) then return a
  let mut a := #[]
  for _ in [:p-1] do a := a.push (← fresh)
  modify fun b => {b with exits := b.exits.insert (p,j) a}
  emit (a.toList.map Int.ofNat)
  return a

-- A gate says the remaining subtree misses at these axis cursors.
-- Exhausted fuel emits an empty clause, which cannot match this DIMACS file.
def visit (ns : Array Node) (axes : Array Nat) (fuel i : Nat) (pos : Pos) : M Int := do
  if i < 2 then return if i == 1 then -1 else 1
  match fuel with
  | 0 => emit []; return 0
  | k+1 =>
    let live := (pos.filter (fun t => axes[i]!.testBit t.1)).mergeSort (fun a b => a.1 ≤ b.1)
    if let some v ← getTheField (·.gates[(i,live)]?) then return v
    let g ← fresh
    modify fun b => {b with gates := b.gates.insert (i,live) g}
    let h := -(g : Int)
    let n := ns[i]!
    let p := n.p
    if p == 0 then
      for (_,c) in n.edges do emit [h,← visit ns axes k c live]
    else
      let (_,j,s) := (live.find? (·.1 == p)).getD (p,0,0)
      let rest := live.filter (·.1 != p)
      let ds ← digits p j
      let mut pre := [h]
      if !n.arrow then
        let r ← cut p j s
        pre := [h,r]
        if let some (d,c) := n.edges.back? then
          if d+1 == p then
            let v ← visit ns axes k c ((p,j,s+1)::rest)
            emit [h,-(r:Int),v]
      let after := (p,j+1,0)::rest
      for (d,c) in n.edges do
        if d+1 == p then continue
        let v ← visit ns axes k c after
        let guard : Clause := if p == 2 then [] else [-(ds[d]! : Int)]
        emit (pre ++ guard ++ if v == -1 then [] else [v])
    return g

def build (ns : Array Node) : Build :=
  ((do
    let g ← visit ns (supports ns) 512 rootId []
    emit [g] : M Unit).run {}).2

def expand (repl : Array (Option Clause)) (c : Clause) : Clause :=
  c.flatMap fun v => if v > 0 then repl[v.toNat]!.getD [v] else [v]

def reduce (b : Build) : CNF Nat := Id.run do
  if b.top != 39787 then return ⟨#[]⟩
  let mut counts := Array.replicate (b.top+1) 0
  for c in b.rows do
    if c.isEmpty then return ⟨#[]⟩
    let h := c.head!
    if h < 0 then counts := counts.modify h.natAbs (·+1)
  let mut gate := Array.replicate (b.top+1) false
  for (_,g) in b.gates do gate := gate.set! g true
  let mut repl : Array (Option Clause) := Array.replicate (b.top+1) none
  for c in b.rows do
    let g := (-c.head!).toNat
    if gate[g]! && counts[g]! == 1 then
      let body := expand repl c.tail
      if body.length ≤ 12 then repl := repl.set! g (some body)
  let mut result := #[]
  for c in b.rows do
    if repl[(-c.head!).toNat]!.isSome then continue
    let row := expand repl c
    if row.contains 0 then return ⟨#[]⟩
    result := result.push (row.map (fun v => (v.natAbs-1,decide (v>0))))
  return ⟨result⟩

def fromTree (ns : Array Node) : CNF Nat := reduce (build ns)

theorem ext {a b : CNF Nat} (h : a.clauses = b.clauses) : a = b := by
  cases a
  cases b
  exact congrArg CNF.mk h

end Cover48.Replay