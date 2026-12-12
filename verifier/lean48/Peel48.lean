import Local48
namespace Cover48.Body
set_option maxHeartbeats 4000000

structure Safe (s : List Nat) : Prop where
  clean : ∀ i ∈ s, Clean i
  sep : ∀ i ∈ s, ∀ j ∈ s, ∀ v, Walk i v → Walk j v → i = j

theorem base_one : kids 1 = [] ∧ (node 1).p = 0 := by native_decide

theorem base_safe : Safe [1] := by
  constructor
  · simp only [List.forall_mem_singleton]
    constructor <;> simp [Siblings,base_one.1]
  · simp

theorem parent_unique {s : List Nat} (nd : (s.flatMap kids).Nodup)
    {i j c : Nat} (hi : i ∈ s) (hj : j ∈ s) (a : c ∈ kids i) (b : c ∈ kids j) :
    i = j := by
  induction s with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    rcases List.mem_cons.mp hi with rfl|hi' <;> rcases List.mem_cons.mp hj with rfl|hj'
    · rfl
    · exact False.elim (nd.2.2 c a c (List.mem_flatMap.mpr ⟨j,hj',b⟩) rfl)
    · exact False.elim (nd.2.2 c b c (List.mem_flatMap.mpr ⟨i,hi',a⟩) rfl)
    · exact ih nd.2.1 hi' hj'

theorem unpack_walk {i p : Nat} {v : Profile} (hp : (node i).p = p) (nz : p ≠ 0)
    (w : Walk i v) :
    ∃ c k t, c ∈ kids i ∧ Walk c t ∧ v = pushDepth p k t ∧
      ((node i).arrow = false → k = 0) ∧ ((node i).arrow = true → t p = 0) := by
  cases w with
  | unit => exact False.elim (nz (hp.symm.trans base_one.2))
  | @step i c k v hi hc hk child =>
    subst p
    exact ⟨c,k,v,hc,child,rfl,hk,fun e => missing child (((facts hi).2.2.2 c hc).2.2 e)⟩

theorem positive {i p : Nat} {v : Profile} (hp : (node i).p = p) (nz : p ≠ 0)
    (w : Walk i v) : 0 < v p := by
  obtain ⟨_,_,_,_,_,rfl,_,_⟩ := unpack_walk hp nz w
  simp [pushDepth,nz]; omega

def active (p : Nat) (s : List Nat) := s.filter (fun i => (node i).p == p)
def idle (p : Nat) (s : List Nat) := s.filter (fun i => (node i).p != p)
def frontSet (p : Nat) (s : List Nat) :=
  (Std.HashSet.ofList (idle p s ++ (active p s).flatMap kids)).toList

def validLayer (p : Nat) (s : List Nat) : Bool :=
  let kind := (node ((active p s).headD 1)).arrow
  p != 0 && (idle p s).all (fun i => !(mask i).testBit p) &&
    (active p s).all (fun i => (node i).arrow == kind) &&
    distinct {} ((active p s).flatMap kids)

theorem layer_sound {p : Nat} {s : List Nat} (ok : validLayer p s = true)
    (next : Safe (frontSet p s)) : Safe s := by
  simp only [validLayer,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.not_eq_true',
    beq_iff_eq] at ok
  obtain ⟨⟨⟨nz,absent⟩,kind⟩,diff⟩ := ok
  have nd := (distinct_ok _ _ diff).1
  have mem (i : Nat) : i ∈ frontSet p s ↔ i ∈ idle p s ∨ i ∈ (active p s).flatMap kids := by
    simp [frontSet]
  have down {i c : Nat} (h : i ∈ active p s) (e : c ∈ kids i) :
      c ∈ frontSet p s := (mem _).mpr (.inr (List.mem_flatMap.mpr ⟨i,h,e⟩))
  have stay {i : Nat} (h : i ∈ idle p s) : i ∈ frontSet p s := (mem _).mpr (.inl h)
  have splitSet {i : Nat} (h : i ∈ s) : i ∈ active p s ∨ i ∈ idle p s := by
    by_cases e : (node i).p = p <;> simp [active,idle,h,e]
  have top {i : Nat} (h : i ∈ active p s) : (node i).p = p :=
    beq_iff_eq.mp (List.mem_filter.mp h).2
  constructor
  · intro i hi
    rcases splitSet hi with a|b
    · exact .mk (fun c hc d hd => next.sep c (down a hc) d (down a hd))
        (fun c hc => next.clean c (down a hc))
    · exact next.clean i (stay b)
  · intro i hi j hj v x y
    rcases splitSet hi with a|a <;> rcases splitSet hj with b|b
    · obtain ⟨c,k,t,hc,wc,ec,hk,zc⟩ := unpack_walk (top a) nz x
      obtain ⟨d,l,u,hd,wd,ed,hl,zd⟩ := unpack_walk (top b) nz y
      have e := ec.symm.trans ed
      have ke : k = l := by
        have same := (kind i a).trans (kind j b).symm
        cases h : (node i).arrow with
        | false => exact (hk h).trans (hl (same.symm.trans h)).symm
        | true =>
          have z := congrFun e p
          simpa [pushDepth,nz,zc h,zd (same.symm.trans h)] using z
      have tu : t = u := by
        funext q
        have z := congrFun e q
        unfold pushDepth at z
        split at z <;> omega
      subst u
      have cd := next.sep c (down a hc) d (down b hd) t wc wd
      subst d
      exact parent_unique nd a b hc hd
    · exact False.elim ((Nat.ne_of_gt (positive (top a) nz x)) (missing y (absent _ b)))
    · exact False.elim ((Nat.ne_of_gt (positive (top b) nz y)) (missing x (absent _ a)))
    · exact next.sep _ (stay a) _ (stay b) v x y

def peelList : List Nat → List Nat → Bool
  | [],s => s == [1]
  | p::ps,s => if (active p s).isEmpty then peelList ps s
    else validLayer p s && peelList ps (frontSet p s)

theorem peelList_sound (ps s : List Nat) (ok : peelList ps s = true) : Safe s := by
  induction ps generalizing s with
  | nil =>
    simp [peelList] at ok
    exact ok.symm ▸ base_safe
  | cons p ps ih =>
    rw [peelList] at ok
    split at ok
    · exact ih _ ok
    · simp only [Bool.and_eq_true] at ok
      exact layer_sound ok.1 (ih _ ok.2)

#print axioms peelList_sound
end Cover48.Body