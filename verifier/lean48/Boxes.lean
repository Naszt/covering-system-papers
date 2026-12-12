import High48
namespace Cover48.Body
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

structure Slot where
  p : Nat
  lo : Nat
  ray : Bool

structure Box where
  bits : Nat
  axes : List Slot

def blank : Box := ⟨0,[]⟩

def extend (p : Nat) (ray : Bool) (b : Box) : Box :=
  if p = 0 then b else
    ⟨b.bits ||| 2^p, if b.bits.testBit p then
      b.axes.map (fun a => if a.p = p then ⟨p,a.lo+1,ray || a.ray⟩ else a)
    else ⟨p,1,ray⟩::b.axes⟩

def boxes : Nat → Nat → List Box
  | 0,_ => []
  | n+1,i => if i = 1 then [blank] else
    ((kids i).flatMap (boxes n)).map (extend (node i).p (node i).arrow)

def apartBox (b c : Box) : Bool :=
  b.axes.any fun a => c.axes.any fun d =>
    a.p == d.p && ((!a.ray && a.lo < d.lo) || (!d.ray && d.lo < a.lo))

abbrev Buckets := Std.HashMap Nat (List Box)

def audit : List Box → Buckets → Bool
  | [],_ => true
  | b::bs,t =>
    let old := t.getD b.bits []
    if old.all (apartBox b) then audit bs (t.insert b.bits (b::old)) else false

def lowBoxes := low.flatMap (boxes 18849)
theorem low_checked : lowBoxes.length = 432070 ∧ audit lowBoxes {} = true := by native_decide
#print axioms low_checked
end Cover48.Body