import Lift48
namespace Cover48.Body
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev Prefix := Nat × Nat × Int

def prepend (p d : Nat) (u : Prefix) : Prefix :=
  if u.1 = p ∧ p ≠ 0 then (p,u.2.1+1,(d:Int)+p*u.2.2) else u

def prefixTable : Array (List Prefix) := Id.run do
  let mut t : Array (List Prefix) := #[]
  for n in nodes do
    let mut set : Std.HashSet Prefix := {}
    if n.arrow then set := set.insert (n.p,0,-1)
    for (d,c) in n.edges do
      for u in t[c]! do set := set.insert (prepend n.p d u)
    t := t.push set.toList
  return t

def prefs (i : Nat) := prefixTable[i]?.getD []

def links (i : Nat) : Bool :=
  let n := node i
  (!n.arrow || (prefs i).contains (n.p,0,-1)) &&
  n.edges.toList.all (fun (d,c) =>
    (prefs c).all (fun u =>
      (!n.arrow || u.1 != n.p) && (prefs i).contains (prepend n.p d u)))

theorem links_ok : ∀ i : Fin 18849, links i = true := by native_decide

def ref (j : Fin 145) : Prefix :=
  let s := entry j
  (s.p,s.len,s.base)

theorem alignment : (∀ j : Fin 145, cap (entry j).p = 491*(entry j).count) ∧
    (prefs rootId).all (fun u => (List.finRange 145).any (fun j => ref j == u)) = true := by
  native_decide

def Early (i : Nat) (x : Nat → Int) :=
  ∀ u ∈ prefs i, ¬((u.1:Int)^(u.2.1 + cap u.1)) ∣ x u.1 - u.2.2

theorem initially {x : Int} (h : ∀ j, ¬Late (entry j) x) : Early rootId (fun _ => x) := by
  intro u hu
  obtain ⟨j,_,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp alignment.2 _ hu)
  have eq : ref j = u := eq_of_beq e
  subst u
  simp only [ref,alignment.1]
  simpa only [Late,Start.power,Int.natCast_pow] using h j

#print axioms alignment
end Cover48.Body