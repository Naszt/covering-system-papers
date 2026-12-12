import Tree48

namespace Cover48
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def primeTest (p : Nat) : Bool := Id.run do
  if p < 2 then return false
  for d in [2:p] do
    if d*d > p then break
    if p % d == 0 then return false
  return true

def graphOK (ns : Array Node) : Bool := Id.run do
  if ns.size != rootId+1 || rootId < 2 || ns[rootId]!.p != 0 then return false
  for i in [:ns.size] do
    let n := ns[i]!
    if (i < 2) != n.edges.isEmpty then return false
    if n.p == 0 then
      if n.arrow then return false
    else if n.p ≥ 491 || !primeTest n.p then return false
    let mut next := 0
    for (d,c) in n.edges do
      if c == 0 || c ≥ i || d < next then return false
      if n.p != 0 && d + n.arrow.toNat ≥ n.p then return false
      next := d+1
  return primeTest 491

-- Each axis is either a singleton depth or an infinite interval [lo,∞).
structure Axis where
  p : Nat
  lo : Nat
  ray : Bool
deriving Inhabited

def apart (a b : Axis) : Bool :=
  a.p == b.p && ((!a.ray && a.lo < b.lo) || (!b.ray && b.lo < a.lo))

def containsDepth (a : Axis) (v : Nat → Nat) : Prop :=
  a.lo ≤ v a.p ∧ (a.ray = false → v a.p = a.lo)

theorem apart_sound {as₁ as₂ : List Axis}
    (h : as₁.any (fun a => as₂.any (apart a)) = true)
    (v : Nat → Nat) (h₁ : ∀ a ∈ as₁, containsDepth a v)
    (h₂ : ∀ b ∈ as₂, containsDepth b v) : False := by
  obtain ⟨a,ha,h⟩ := List.any_eq_true.mp h
  obtain ⟨b,hb,h⟩ := List.any_eq_true.mp h
  obtain ⟨la,ea⟩ := h₁ a ha
  obtain ⟨lb,eb⟩ := h₂ b hb
  simp [apart] at h
  rw [h.1] at la ea
  rcases h.2 with ⟨r,t⟩ | ⟨r,t⟩
  · have := ea r
    omega
  · have := eb r
    omega

def bump (p : Nat) (ray : Bool) : List Axis → List Axis
  | [] => [⟨p,1,ray⟩]
  | a::as => if a.p == p then ⟨p,a.lo+1,ray⟩::as else a::bump p ray as

-- Only equal radicals need pairwise tests. Retain multiplicity through sums.
def lowOK (ns : Array Node) (roots : Array Nat) : Bool := Id.run do
  let mut buckets : Std.HashMap Nat (List (List Axis)) := {}
  let mut work : Array (Nat × Nat × List Axis) := roots.map (·,1,[])
  let mut count := 0
  for _ in [:5000000] do
    if work.isEmpty then return count == 432070 && buckets.size == 99366
    let (i,r,axes) := work.back!
    work := work.pop
    if i == 1 then
      let old := buckets.getD r []
      for other in old do
        if !axes.any (fun a => other.any (apart a)) then return false
      buckets := buckets.insert r (axes::old)
      count := count+1
    else
      let n := ns[i]!
      if n.p > 83 || axes.any (fun a => a.p == n.p && a.ray) then return false
      let r' := if n.p == 0 || r % n.p == 0 then r else r*n.p
      let axes' := if n.p == 0 then axes else bump n.p n.arrow axes
      for (_,c) in n.edges do work := work.push (c,r',axes')
  return false

-- At each exact depth or common ray, reject repeated residual nodes BEFORE union.
def stripAxis (ns : Array Node) (p : Nat) (input : Array Nat) : Array Nat := Id.run do
  let mut todo := input
  let mut out : Std.HashSet Nat := {}
  for _ in [:16] do
    let mut layer : Std.HashSet Nat := {}
    let mut tails : Std.HashSet Nat := {}
    let mut next := #[]
    for i in todo do
      let n := ns[i]!
      if n.p != p then
        if layer.contains i then return #[]
        layer := layer.insert i
        out := out.insert i
      else
        for (_,c) in n.edges do
          if n.arrow then
            if ns[c]!.p == p || tails.contains c then return #[]
            tails := tails.insert c
            out := out.insert c
          else next := next.push c
    if next.isEmpty then return out.toArray
    if !tails.isEmpty then return #[]
    todo := next
  return #[]

-- Two distinct digits with the same residual child collide at one depth.
example : stripAxis #[default,default,⟨3,true,#[(0,1),(1,1)]⟩] 3 #[2] = #[] := by native_decide
-- A fixed depth one is disjoint from a ray beginning at depth two.
example : stripAxis #[default,default,⟨3,true,#[(0,1)]⟩,
    ⟨3,false,#[(0,1),(1,2)]⟩] 3 #[3] = #[1] := by native_decide

def orders : Array (Array Nat) :=
  (((include_str "orders.txt").splitOn "\n").filter (!·.isEmpty)).toArray.map
    (fun line => (line.trimAscii.toString.splitOn " ").toArray.map String.toNat!)

def depthOK (ns : Array Node) : Bool := Id.run do
  if !graphOK ns || orders.size != 70 then return false
  let mut low := #[]
  let mut last := 83
  let mut k := 0
  for (_,i) in ns[rootId]!.edges do
    let n := ns[i]!
    if n.p ≤ 83 then
      low := low.push i
    else
      if k ≥ orders.size || !n.arrow || n.p ≤ last || n.edges.size+1 != n.p then return false
      last := n.p
      let mut seen : Std.HashSet Nat := {}
      let mut group := #[i]
      if orders[k]!.isEmpty || orders[k]![0]! != n.p then return false
      for p in orders[k]! do
        if p < 2 || p > n.p || seen.contains p then return false
        seen := seen.insert p
        group := stripAxis ns p group
        if group.isEmpty then return false
      if group != #[1] then return false
      k := k+1
  return k == 70 && lowOK ns low

theorem depths_checked : depthOK nodes = true := by native_decide
#print axioms depths_checked
end Cover48