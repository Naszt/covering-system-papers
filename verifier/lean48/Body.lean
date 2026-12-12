import Assembly
namespace Cover48.Body
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def alphabet : List Nat :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,
   97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,
   191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,
   281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,
   389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487]

theorem axesOK : ∀ p ∈ alphabet, 1 < p ∧ Nat.gcd p 491 = 1 ∧
    ∀ q ∈ alphabet, p ≠ q → Nat.gcd p q = 1 := by native_decide

structure Word where
  p : Nat
  m : Nat
  a : Nat
deriving Inhabited

def volume : List Word → Nat
  | [] => 1
  | w::ws => w.m * volume ws

def Good : List Word → Prop
  | [] => True
  | w::ws => w.p ∈ alphabet ∧ Nat.Coprime w.m 491 ∧
      (∀ q ∈ alphabet, q ≠ w.p → Nat.Coprime w.m q) ∧
      (∃ k : Nat, w.m = w.p ^ k) ∧
      (∀ u ∈ ws, u.p ≠ w.p) ∧ Good ws

def insertDigit (p d k : Nat) : List Word → List Word
  | [] => [⟨p,p^(k+1),p^k-1 + d*p^k⟩]
  | w::ws =>
    if w.p = p then
      ⟨p,p^(k+1)*w.m,p^k-1 + d*p^k + p^(k+1)*w.a⟩ :: ws
    else w :: insertDigit p d k ws

theorem volume_insert (p d k : Nat) (ws : List Word) :
    volume (insertDigit p d k ws) = p^(k+1) * volume ws := by
  induction ws with
  | nil => simp [volume,insertDigit]
  | cons w ws ih =>
    simp only [insertDigit]
    split
    · simp only [volume,Nat.mul_assoc]
    · simp only [volume,ih,Nat.mul_left_comm w.m (p^(k+1))]

theorem absent_insert {q p d k : Nat} {ws : List Word}
    (h : ∀ u ∈ ws, u.p ≠ q) (hp : p ≠ q) :
    ∀ u ∈ insertDigit p d k ws, u.p ≠ q := by
  induction ws with
  | nil => simpa [insertDigit] using hp
  | cons w ws ih =>
    simp only [List.forall_mem_cons] at h
    simp only [insertDigit]
    split
    · exact List.forall_mem_cons.mpr ⟨hp,h.2⟩
    · exact List.forall_mem_cons.mpr ⟨h.1,ih h.2⟩

theorem good_insert {p : Nat} (hp : p ∈ alphabet) (d k : Nat)
    {ws : List Word} (g : Good ws) : Good (insertDigit p d k ws) := by
  have h491 : Nat.Coprime p 491 := (axesOK p hp).2.1
  have hq : ∀ q ∈ alphabet, q ≠ p → Nat.Coprime p q :=
    fun q h ne => (axesOK p hp).2.2 q h (Ne.symm ne)
  induction ws with
  | nil =>
    exact ⟨hp,h491.pow_left _,fun q h ne => (hq q h ne).pow_left _,
      ⟨k+1,rfl⟩,by simp,trivial⟩
  | cons w ws ih =>
    obtain ⟨hw,hf,hc,⟨l,hl⟩,hn,ht⟩ := g
    simp only [insertDigit]
    split
    · next e =>
      subst p
      exact ⟨hp,(h491.pow_left _).mul_left hf,
        fun q h ne => ((hq q h ne).pow_left _).mul_left (hc q h ne),
        ⟨k+1+l,by simp only [hl,Nat.pow_add]⟩,hn,ht⟩
    · next e =>
      exact ⟨hw,hf,hc,⟨l,hl⟩,absent_insert hn (Ne.symm e),ih ht⟩

theorem good_fresh {ws : List Word} (g : Good ws) : Nat.Coprime (volume ws) 491 := by
  induction ws with
  | nil => exact Nat.coprime_one_left _
  | cons w ws ih => exact g.2.1.mul_left (ih g.2.2.2.2.2)

-- The second argument of pick is the pending repeat count for one layer.
structure Family where
  size : Nat
  least : Nat
  pick : Nat → Nat → List Word
  valid : ∀ i k, i < size → Good (pick i k) ∧ least ≤ volume (pick i k)

def empty : Family := ⟨0,0,fun _ _ => [],by intros; omega⟩
def unit : Family := ⟨1,1,fun _ _ => [],fun _ _ _ => ⟨trivial,Nat.le_refl _⟩⟩

def join (a b : Family) : Family :=
  if a.size == 0 then b else if b.size == 0 then a else
  { size := a.size + b.size
    least := min a.least b.least
    pick := fun i k => if i < a.size then a.pick i k else b.pick (i-a.size) k
    valid := by
      intro i k hi
      split
      · next h =>
        obtain ⟨g,l⟩ := a.valid i k h
        exact ⟨g,Nat.le_trans (Nat.min_le_left _ _) l⟩
      · obtain ⟨g,l⟩ := b.valid (i-a.size) k (by omega)
        exact ⟨g,Nat.le_trans (Nat.min_le_right _ _) l⟩ }

def digit (p d : Nat) (a : Family) : Family :=
  if hp : p ∈ alphabet then
    { size := a.size
      least := p*a.least
      pick := fun i k => insertDigit p d k (a.pick i 0)
      valid := by
        intro i k hi
        obtain ⟨g,l⟩ := a.valid i 0 hi
        refine ⟨good_insert hp d k g,?_⟩
        rw [volume_insert]
        apply Nat.mul_le_mul _ l
        have pos := (axesOK p hp).1
        simpa using Nat.pow_le_pow_right (show p > 0 by omega) (show 1 ≤ k+1 by omega) }
  else empty

def layers (n : Nat) (a : Family) : Family :=
  { size := n*a.size
    least := a.least
    pick := fun i _ => a.pick (i%a.size) (i/a.size)
    valid := by
      intro i k hi
      have pos : 0 < a.size := by
        apply Classical.byContradiction
        intro h
        rw [show a.size = 0 by omega,Nat.mul_zero] at hi
        omega
      exact a.valid _ _ (Nat.mod_lt i pos) }

def limits (ns : Array Node) : Array Nat := Id.run do
  let mut cuts := Array.replicate 491 0
  for (p,_) in starts ns do cuts := cuts.modify p (· + 491)
  return cuts

def forks (p : Nat) (child : Nat → Family) (es : List (Nat × Nat)) : Family :=
  es.foldr (fun (d,c) tail =>
    join (if p == 0 then child c else digit p d (child c)) tail) empty

def buildAt (ns : Array Node) (cuts : Array Nat) (i : Nat) (child : Nat → Family) : Family :=
  if i < 2 then (if i == 0 then empty else unit) else
  let n := ns[i]?.getD default
  let group := forks n.p (fun c => if c < i then child c else empty) n.edges.toList
  if n.arrow then layers (cuts[n.p]?.getD 0) group else group

-- The table shares continuations. Each edge can only refer to an earlier row.
def tabulate (ns : Array Node) (cuts : Array Nat) (n : Nat) : Array Family :=
  n.fold (fun i _ tab =>
    tab.push (buildAt ns cuts i (fun c => tab[c]?.getD empty))) #[]

def compile (ns : Array Node) : Family :=
  (tabulate ns (limits ns) ns.size)[rootId]?.getD empty

def mainFamily := compile nodes

theorem bounds : mainFamily.size = bodySize ∧ mainFamily.least = 48 := by native_decide
def path (i : Fin bodySize) := mainFamily.pick i.val 0

theorem sound (i : Fin bodySize) : Good (path i) ∧ 48 ≤ volume (path i) := by
  rw [← bounds.2]
  exact mainFamily.valid i 0 (by rw [bounds.1]; exact i.isLt)

def witness : Fin bodySize :=
  ⟨293291079029480937500961648336966323795709379706207705415189095087267951409285627943704972013112152732498631623147305394699830362188999,
   by decide⟩
#print axioms sound
end Cover48.Body