import Factors
import Replay
namespace Cover48.Body
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def node (i : Nat) := nodes[i]?.getD default
def kids (i : Nat) := (node i).edges.toList.map Prod.snd
def supportTable := Replay.supports nodes
def mask (i : Nat) := supportTable[i]?.getD 0

def distinct (seen : Std.HashSet Nat) : List Nat → Bool
  | [] => true
  | a::as => if a ∈ seen then false else distinct (seen.insert a) as

theorem distinct_ok (xs : List Nat) (s : Std.HashSet Nat) (h : distinct s xs = true) :
    xs.Nodup ∧ ∀ a ∈ xs, a ∉ s := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    simp only [distinct] at h
    split at h
    · contradiction
    · next ha =>
      obtain ⟨nd,miss⟩ := ih _ h
      refine ⟨List.nodup_cons.mpr ⟨fun e => miss a e (by simp),nd⟩,?_⟩
      exact List.forall_mem_cons.mpr ⟨ha,fun b hb he => miss b hb (Std.HashSet.mem_insert.mpr (.inr he))⟩

def checks (i : Nat) : Bool :=
  let n := node i
  distinct {} (kids i) &&
  (n.p == 0 || (alphabet.contains n.p && (mask i).testBit n.p)) &&
  (!n.arrow || n.p != 0) &&
  (kids i).all (fun c => c < i && (mask c ||| mask i) == mask i &&
    (!n.arrow || !(mask c).testBit n.p))

theorem layout : nodes.size = 18849 ∧ rootId = 18848 ∧
    ∀ i : Fin 18849, checks i.val = true := by native_decide

theorem facts {i : Nat} (hi : i < 18849) :
    (kids i).Nodup ∧
    ((node i).p = 0 ∨ (node i).p ∈ alphabet ∧ (mask i).testBit (node i).p = true) ∧
    ((node i).arrow = true → (node i).p ≠ 0) ∧
    ∀ c ∈ kids i, c < i ∧ (mask c ||| mask i) = mask i ∧
       ((node i).arrow = true → (mask c).testBit (node i).p = false) := by
  have h := layout.2.2 ⟨i,hi⟩
  change checks i = true at h
  simp only [checks,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,
    Bool.not_eq_true',bne_iff_ne,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨nd,hp⟩,ha⟩,ch⟩ := h
  refine ⟨(distinct_ok _ _ nd).1,hp,fun ht => ha.resolve_left (by simp [ht]),?_⟩
  intro c hc
  obtain ⟨⟨lt,sub⟩,no⟩ := ch c hc
  exact ⟨lt,sub,fun ht => no.resolve_left (by simp [ht])⟩

abbrev Profile := Nat → Nat

def pushDepth (p k : Nat) (v : Profile) : Profile :=
  fun q => if p ≠ 0 ∧ p = q then k+1+v q else v q

-- No finite cut is imposed on an arrow here.
inductive Walk : Nat → Profile → Prop
  | unit : Walk 1 (fun _ => 0)
  | step {i c k : Nat} {v : Profile} (hi : i < 18849)
      (hc : c ∈ kids i) (hk : (node i).arrow = false → k = 0)
      (child : Walk c v) : Walk i (pushDepth (node i).p k v)

theorem missing {i q : Nat} {v : Profile} (w : Walk i v)
    (absent : (mask i).testBit q = false) : v q = 0 := by
  induction w with
  | unit => rfl
  | @step i c k v hi hc hk child ih =>
    obtain ⟨_,hp,_,ch⟩ := facts hi
    have sub := (ch c hc).2.1
    have eq := congrArg (fun n : Nat => n.testBit q) sub
    simp only [Nat.testBit_or,absent,Bool.or_false] at eq
    unfold pushDepth
    split
    · next h =>
      obtain ⟨nz,rfl⟩ := h
      rw [(hp.resolve_left nz).2] at absent
      contradiction
    · exact ih eq

theorem peel {i c d k l : Nat} {v w : Profile} (hi : i < 18849)
    (hc : c ∈ kids i) (hd : d ∈ kids i)
    (hk : (node i).arrow = false → k = 0) (hl : (node i).arrow = false → l = 0)
    (a : Walk c v) (b : Walk d w)
    (e : pushDepth (node i).p k v = pushDepth (node i).p l w) :
    k = l ∧ v = w := by
  have same : k = l := by
    cases ht : (node i).arrow with
    | false => exact (hk ht).trans (hl ht).symm
    | true =>
      obtain ⟨_,_,nz,ch⟩ := facts hi
      have h := congrFun e (node i).p
      simpa [pushDepth,nz ht,missing a ((ch c hc).2.2 ht),
        missing b ((ch d hd).2.2 ht)] using h
  subst l
  refine ⟨rfl,?_⟩
  funext q
  have h := congrFun e q
  unfold pushDepth at h
  split at h <;> omega

#print axioms peel
end Cover48.Body