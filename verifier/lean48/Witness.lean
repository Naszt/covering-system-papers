import Tree48
import Bridge

namespace Cover48

-- Zero extra repeats in every arrow along the path.
def checkPath (x : Nat) (choices : List Nat) : Bool := Id.run do
  let mut id := rootId
  let mut modulus := 1
  let mut place := Array.replicate 491 1
  for d in choices do
    let n := nodes[id]!
    let some (_,c) := n.edges.find? (fun e => e.1 == d) | return false
    if n.p != 0 then
      if d ≥ n.p || (n.arrow && d+1 == n.p) then return false
      if (x / place[n.p]!) % n.p != d then return false
      modulus := modulus*n.p
      place := place.modify n.p (· * n.p)
    id := c
  return id == 1 && modulus == 48

theorem first_layer_22 : checkPath 22 [74,0,1,0,1,1,0] = true := by native_decide

-- Earlier prefix lengths cannot overtake later ranks on one prime axis.
theorem tail_order (s t : Start) (d e : Fin 491)
    (hlen : s.len ≤ t.len) (hrank : s.rank < t.rank) :
    s.len + tailDepth s d < t.len + tailDepth t e := by
  unfold tailDepth
  omega

theorem tail_digit_unique (s : Start) (d e : Fin 491)
    (h : s.len + tailDepth s d = s.len + tailDepth s e) : d = e := by
  unfold tailDepth at h
  omega

#print axioms first_layer_22
#print axioms tail_order
end Cover48
