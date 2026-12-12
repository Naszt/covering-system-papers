import Tree48
import Bridge

namespace Cover48
set_option maxHeartbeats 4000000

-- Words are written least significant digit first.
def unpack (p : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | _+1, 0 => []
  | k+1, w+1 => w%p :: unpack p k (w/p)

def pack (p : Nat) (w : List Nat) :=
  w.foldr (fun d a => d+1+p*a) 0

def words := (starts nodes).map fun (p,w) => (p,unpack p 64 w)

def before (a b : Nat × List Nat) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.length != b.2.length then a.2.length < b.2.length
  else a.2.lex b.2

def sortedWords := (words.toList.mergeSort before).toArray

def makeEntry (i : Fin 145) : Start :=
  let (p,w) := sortedWords[i.val]!
  let group := sortedWords.filter (·.1 == p)
  let j := group.findIdx (·.2 == w)
  let v := w.foldr (fun d a => d+p*a) 0
  if h : j < group.size then ⟨p,w.length,v,j,group.size,h⟩
  else ⟨0,0,0,0,1,by decide⟩

def entries := Array.ofFn makeEntry
def entry (i : Fin 145) : Start := entries[i.val]'(by simp [entries])

def inv491 (p : Nat) : Nat := ((List.range 491).find? (fun a => p*a%491 == 1)).getD 0

def entriesOK : Bool := Id.run do
  let ws := starts nodes
  if ws.size != 145 || sortedWords.size != 145 then return false
  for (p,w) in ws do
    if p < 2 || pack p (unpack p 64 w) != w then return false
  for h : i in [:145] do
    have hi : i < 145 := h.2.1
    let s := entry ⟨i,hi⟩
    if s.p < 2 || s.p ≥ 491 then return false
    if i > 0 then
      let t := entry ⟨i-1,by omega⟩
      if !before sortedWords[i-1]! sortedWords[i]! then return false
      if t.p == s.p then
        if t.rank+1 != s.rank || t.len > s.len || t.count != s.count then return false
      else if t.rank+1 != t.count || s.rank != 0 then return false
    else if s.rank != 0 then return false
  let last := entry ⟨144,by decide⟩
  return last.rank+1 == last.count

theorem entries_checked : entriesOK = true := by native_decide

theorem pairwise : ∀ i j : Fin 145, 1 < (entry i).p ∧
    ((entry i).p ≠ (entry j).p → Nat.gcd (entry i).p (entry j).p = 1) ∧
    (i < j → (entry i).p = (entry j).p →
      (entry i).len ≤ (entry j).len ∧ (entry i).rank < (entry j).rank) := by native_decide

theorem inverses : ∀ i : Fin 145,
    ((entry i).p : Int) * ↑(inv491 (entry i).p) % 491 = 1 ∧
    Nat.gcd (entry i).p 491 = 1 := by native_decide

private theorem pow_one (a : Int) (h : a % 491 = 1) (n : Nat) :
    a^n % 491 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ, Int.mul_emod, ih, h]; decide

def extra (s : Start) (d : Fin 491) : Row :=
  let k := s.len + tailDepth s d
  ⟨s.p^k * 491, s.base + ((s.p:Int)*↑(inv491 s.p))^k * ((d.val:Int)-s.base)⟩

theorem extra_fits (i : Fin 145) (d : Fin 491) :
    Fits (entry i) d (extra (entry i) d) := by
  let s := entry i
  let k := s.len + tailDepth s d
  let u := (inv491 s.p : Int)
  obtain ⟨hinv,hg⟩ := inverses i
  refine ⟨?_,?_,?_⟩
  · exact (Nat.lcm_eq_mul_iff.mpr (Or.inr (Or.inr
      (Nat.Coprime.pow_left k (show Nat.Coprime s.p 491 from hg)).gcd_eq_one))).symm
  · change (↑(s.p^k) : Int) ∣ s.base + ((s.p:Int)*u)^k * ((d.val:Int)-s.base) - s.base
    rw [Int.natCast_pow,Int.mul_pow,Int.mul_assoc]
    exact ⟨u^k * ((d.val:Int)-s.base), by omega⟩
  · rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    change (s.base + ((s.p:Int)*u)^k * ((d.val:Int)-s.base)) % 491 = (d.val:Int) % 491
    rw [← Int.add_emod_emod, Int.mul_emod, pow_one _ hinv, Int.one_mul,
      Int.emod_emod, Int.add_emod_emod]
    congr 1
    omega

theorem concrete_late_hit (i : Fin 145) (x : Int) (h : Late (entry i) x) :
    ∃ d, Hit (extra (entry i) d) x :=
  late_hit _ x h _ (extra_fits i)

#print axioms concrete_late_hit
end Cover48