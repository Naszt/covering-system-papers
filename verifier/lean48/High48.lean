import Peel48
namespace Cover48.Body
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def tables := (kids rootId).filter (fun i => 83 < (node i).p)
def low := (kids rootId).filter (fun i => (node i).p ≤ 83)

def hints : List (List Nat) :=
  (((include_str "orders.txt").splitOn "\n").filter (!·.isEmpty)).map
    (fun line => (line.trimAscii.toString.splitOn " ").map String.toNat!)

def verifyHigh : List (List Nat) → List Nat → Bool
  | [],[] => true
  | ps::rest,i::is => peelList (ps.flatMap (List.replicate 8)) [i] && verifyHigh rest is
  | _,_ => false

theorem high_sound (hs : List (List Nat)) (s : List Nat) (ok : verifyHigh hs s = true) :
    ∀ i ∈ s, Clean i := by
  induction hs generalizing s with
  | nil => cases s <;> simp [verifyHigh] at *
  | cons ps rest ih =>
    cases s with
    | nil => simp
    | cons i is =>
      simp only [verifyHigh,Bool.and_eq_true] at ok
      exact List.forall_mem_cons.mpr ⟨(peelList_sound _ _ ok.1).clean i (by simp),ih is ok.2⟩

theorem high_checked : verifyHigh hints tables = true := by native_decide

theorem cross : ∀ i ∈ tables, ∀ j ∈ kids rootId, i ≠ j →
    ((node i).p ≠ 0 ∧ (mask j).testBit (node i).p = false) ∨
    ((node j).p ≠ 0 ∧ (mask i).testBit (node j).p = false) := by native_decide

theorem high_separate {i j : Nat} {v : Profile}
    (hi : i ∈ tables) (hj : j ∈ kids rootId) (a : Walk i v) (b : Walk j v) : i = j := by
  apply Classical.byContradiction
  intro ne
  rcases cross i hi j hj ne with ⟨nz,e⟩|⟨nz,e⟩
  · exact Nat.ne_of_gt (positive rfl nz a) (missing b e)
  · exact Nat.ne_of_gt (positive rfl nz b) (missing a e)

theorem depth_of_low (small : Safe low) : DepthSeparated := by
  have splitRoots {i : Nat} (h : i ∈ kids rootId) : i ∈ tables ∨ i ∈ low := by
    simp [tables,low,h]
    omega
  apply depth_of_clean
  constructor
  · intro i hi j hj v a b
    rcases splitRoots hi with h|h
    · exact high_separate h hj a b
    rcases splitRoots hj with t|t
    · exact (high_separate t hi b a).symm
    exact small.sep i h j t v a b
  · intro i hi
    rcases splitRoots hi with h|h
    · exact high_sound hints tables high_checked i h
    · exact small.clean i h

#print axioms depth_of_low
end Cover48.Body