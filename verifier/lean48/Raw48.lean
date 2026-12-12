import Gate48
namespace Cover48.Cert
open Body Replay
set_option maxHeartbeats 4000000

inductive Tag where
  | one
  | gate (i : Nat) (s : Pos)
  | cut (p j k : Nat)
  | exit (p j d : Nat)
deriving Inhabited, DecidableEq

abbrev Tags := Array Tag

def tags (b : Build) : Tags := Id.run do
  let mut a := Array.replicate (b.top+1) Tag.one
  for ((i,s),g) in b.gates do a := a.set! g (.gate i s)
  for ((p,j,k),g) in b.cuts do a := a.set! g (.cut p j k)
  for ((p,j),ds) in b.exits do
    for d in [:ds.size] do a := a.set! ds[d]! (.exit p j d)
  return a

def tag (a : Tags) (v : Int) := a[v.natAbs]?.getD .one

def Meaning (t : Tape) : Tag → Prop
  | .one => True
  | .gate i s => Gate t i s
  | .cut p j k => k < t.len p j
  | .exit p j d => t.digit p j = d

def Holds (a : Tags) (t : Tape) (v : Int) :=
  if v > 0 then Meaning t (tag a v) else ¬Meaning t (tag a v)

def Sat (a : Tags) (t : Tape) (c : Clause) :=
  ∃ v ∈ c, Holds a t v

theorem cons (a : Tags) (t : Tape) (v : Int) (c : Clause) :
    Sat a t (v::c) ↔ Holds a t v ∨ Sat a t c := by simp [Sat]

def makeEdges (f : Nat → Node) (n : Nat) := (Array.range n).map fun i => Std.HashSet.ofList (f i).edges.toList
def edgeSets := makeEdges node 18849

theorem edge_mem (f : Nat → Node) {i c d n : Nat} (hi : i < n)
    (h : ((makeEdges f n)[i]?.getD {}).contains (d,c) = true) :
    (d,c) ∈ (f i).edges.toList := by
  have lt : i < (makeEdges f n).size := by simpa [makeEdges]
  simp [Array.getElem?_eq_getElem lt] at h
  simpa [makeEdges,Std.HashSet.mem_ofList] using h

def edgeOK (i : Nat) (d : Option Nat) (c : Nat) : Bool :=
  match d with
  | none => (kids i).contains c
  | some u => (edgeSets[i]?.getD {}).contains (u,c)

theorem edge_ok {i c d : Nat} (hi : i < 18849) (h : edgeOK i (some d) c = true) :
    (d,c) ∈ (node i).edges.toList := by
  exact edge_mem node hi h

-- An empty consequent is the unit leaf. Any nonempty consequent must
-- carry a genuine child gate whose live cursors agree with the update.
def target (a : Tags) (i : Nat) (d : Option Nat) (s : Pos) (c : Clause) : Bool :=
  match c with
  | [] => edgeOK i d 1
  | v::_ => if v ≤ 0 then edgeOK i d 1 else
    match tag a v with
    | .gate j r => edgeOK i d j && checkPos j s r
    | _ => false

theorem target_ok {a : Tags} {i : Nat} {d : Option Nat} {s : Pos} {c : Clause}
    {t : Tape} (h : target a i d s c = true)
    (fire : ∀ j, edgeOK i d j = true → Gate t j s) : Sat a t c := by
  have no : edgeOK i d 1 = true → False := by
    intro e
    obtain ⟨_,m,_⟩ := fire 1 e
    exact unit_hit m.1
  cases c with
  | nil => exact False.elim (no h)
  | cons v vs =>
    rw [target] at h
    split at h
    · exact False.elim (no h)
    · next pos =>
      split at h <;> try contradiction
      next j r eq =>
        simp only [Bool.and_eq_true] at h
        refine ⟨v,by simp,?_⟩
        rw [Holds,if_pos (by omega),eq]
        exact gate_project (fire j h.1) h.2

def exitTest (a : Tags) (i p j : Nat) (s : Pos) (c : Clause) : Bool :=
  let r := setPos s p (j+1,0)
  if p = 2 then target a i (some 0) r c else
    match c with
    | [] => false
    | v::vs =>
      match tag a v with
      | .exit q k d => v < 0 && q == p && k == j && target a i (some d) r vs
      | _ => false

theorem exit_ok {a : Tags} {i p j u : Nat} {s : Pos} {c : Clause} {t : Tape}
    (g : Gate t i s) (hi : i < 18849) (hn : 2 ≤ i) (hp : (node i).p = p)
    (big : 1 < p) (cur : cursor s p = (j,u))
    (stop : (node i).arrow = false → ¬ u < t.len p j)
    (h : exitTest a i p j s c = true) : Sat a t c := by
  have fire (d : Nat) (hd : t.digit p j = d) (k : Nat) (e : edgeOK i (some d) k = true) :=
    gate_exit g hi hn (edge_ok hi e) hp big cur stop hd
  simp only [exitTest] at h
  split at h
  · next he =>
    have small := t.small p j big
    exact target_ok h (fire 0 (by omega))
  · cases c with
    | nil => contradiction
    | cons v vs =>
      dsimp only at h
      split at h <;> try contradiction
      next q k d eq =>
        simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
        obtain ⟨⟨⟨neg,rfl⟩,rfl⟩,targeted⟩ := h
        rw [cons,Holds,if_neg (by omega),eq,Meaning]
        by_cases choice : t.digit q k = d
        · exact .inr (target_ok targeted (fire d choice))
        · exact .inl choice

def gateTest (a : Tags) (i : Nat) (s : Pos) (c : Clause) : Bool :=
  let n := node i
  let p := n.p
  if 2 ≤ i ∧ i < 18849 then
    if p = 0 then target a i none s c else
    let (j,u) := cursor s p
    if n.arrow then exitTest a i p j s c else
      match c with
      | [] => false
      | v::vs => if tag a v = .cut p j u then
          if v > 0 then exitTest a i p j s vs
          else target a i (some (p-1)) (setPos s p (j,u+1)) vs
        else false
  else false

theorem gate_ok {a : Tags} {i : Nat} {s : Pos} {c : Clause} {t : Tape}
    (g : Gate t i s) (h : gateTest a i s c = true) : Sat a t c := by
  simp only [gateTest] at h
  split at h <;> try contradiction
  next bounds =>
    obtain ⟨hn,hi⟩ := bounds
    split at h
    · next hs =>
      apply target_ok h
      intro j e
      have mem : j ∈ kids i := List.contains_iff_mem.mp e
      obtain ⟨⟨d,c⟩,edge,rfl⟩ := List.mem_map.mp mem
      exact gate_sum g hi hn edge hs
    · next nz =>
      have big := (axesOK _ (((facts hi).2.1.resolve_left nz).1)).1
      generalize he : cursor s (node i).p = pair at h
      obtain ⟨j,u⟩ := pair
      dsimp only at h
      split at h
      · next ha => exact exit_ok g hi hn rfl big he (by simp [ha]) h
      · cases c with
        | nil => contradiction
        | cons v vs =>
          dsimp only at h
          split at h <;> try contradiction
          next eq =>
            rw [cons,Holds,eq,Meaning]
            split at h
            · next pos =>
              rw [if_pos pos]
              by_cases more : u < t.len (node i).p j
              · exact .inl more
              · exact .inr (exit_ok g hi hn rfl big he (fun _ => more) h)
            · next neg =>
              rw [if_neg neg]
              by_cases more : u < t.len (node i).p j
              · exact .inr (target_ok h (fun _ e =>
                  gate_repeat g hi hn (edge_ok hi e) rfl (by omega) he more))
              · exact .inl more

end Cover48.Cert