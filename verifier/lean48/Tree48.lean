import Std

namespace Cover48
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

structure Node where
  p : Nat
  arrow : Bool
  edges : Array (Nat × Nat)
deriving Inhabited

def nodes : Array Node := Id.run do
  let lines := (include_str "tree.dat").splitOn "\n"
  let mut ns := #[]
  for line in lines.tail do
    if line.isEmpty then continue
    let a := (line.trimAscii.toString.splitOn " ").toArray.map (fun s => s.toNat!)
    let mut edges := #[]
    for j in [:((a.size-2)/2)] do
      edges := edges.push (a[2*j+2]!, a[2*j+3]!)
    ns := ns.push ⟨a[0]!,a[1]! == 1,edges⟩
  return ns

def rootId := ((include_str "tree.dat").takeWhile Char.isDigit).toString.toNat!

-- A word with low digit d followed by w has code d+1+p*code(w).
def starts (ns : Array Node) : Array (Nat × Nat) := Id.run do
  let mut table : Array (Array (Nat × Nat)) := #[]
  for n in ns do
    let mut s : Std.HashSet (Nat × Nat) := {}
    for (d,c) in n.edges do
      if c ≥ table.size then return #[]
      for (q,w) in table[c]! do
        if q == n.p && n.arrow then return #[]
        s := s.insert (q, if q == n.p then d+1+q*w else w)
    if n.arrow then s := s.insert (n.p,0)
    table := table.push s.toArray
  return table[rootId]!

structure Stats where
  families : Nat
  rows : Nat
  least : Nat
deriving Inhabited, BEq, Repr

def compute (ns : Array Node) : Stats := Id.run do
  let ws := starts ns
  let mut cuts := Array.replicate 491 0
  for (q,_) in ws do cuts := cuts.modify q (· + 491)
  let mut t : Array Stats := #[⟨0,0,0⟩,⟨1,1,1⟩]
  for n in ns.extract 2 ns.size do
    if n.p ≥ 491 then return default
    let mut f := 0
    let mut r := 0
    let mut m := 0
    for (_,c) in n.edges do
      let v := t[c]!
      f := f + v.families
      r := r + v.rows
      if v.least > 0 && (m == 0 || v.least < m) then m := v.least
    t := t.push ⟨f, if n.arrow then r * cuts[n.p]! else r, m * max 1 n.p⟩
  return t[rootId]!

def total : Nat :=
  293291079029480937500961648336966323795709379706207705415189095087267951409285627943704972013113139023038032921462701036171400178441694

def checkTree : Bool :=
  nodes.size == 18849 && rootId == 18848 && (starts nodes).size == 145 &&
  compute nodes == ⟨438105746061241995, total - 145 * 491, 48⟩

theorem tree_checked : checkTree = true := by native_decide

#print axioms tree_checked
end Cover48
