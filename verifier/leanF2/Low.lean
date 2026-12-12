import Terminal
import Std.Data.HashMap
open Finset
namespace BinaryCover

def lowD (c : Cell) (p : I) : ℕ :=
  match c.find? (fun a => a.1 == p) with
  | none => 0
  | some (_,w) => w.length

def lows : List I := (List.finRange 127).take 14
def pattern (d : Depth) := lows.map d
def price (d : Depth) := (lows.map fun i => d i * wt i).sum
def proper (c : Cell) :=
  c.all (fun a => decide (a.1.val < 14 ∧ a.2.length ≤ cut a.1 + 1)) &&
  decide (8 ≤ price (lowD c))

theorem price_le (d : Depth) : price d ≤ weight d := by
  have nd : lows.Nodup := by native_decide
  unfold price weight
  rw [← List.sum_toFinset (fun i => d i * wt i) nd]
  exact sum_le_sum_of_subset (subset_univ _)

theorem positiveD {c : Cell} {i : I} (h : 0 < lowD c i) :
    ∃ w, (i,w) ∈ c ∧ lowD c i = w.length := by
  unfold lowD at *
  cases he : c.find? (fun a => a.1 == i) with
  | none => rw [he] at h; contradiction
  | some a =>
    obtain ⟨p,w⟩ := a
    have e := List.find?_some he
    have eq : p = i := eq_of_beq e
    subst p
    exact ⟨w,List.mem_of_find?_eq_some he,rfl⟩

theorem low_ok {c : Cell} (hc : proper c = true) :
    (∀ i, 14 ≤ i.val → lowD c i = 0) ∧ Small (lowD c) ∧ 8 ≤ weight (lowD c) := by
  simp only [proper, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  have supp (i : I) (h : 14 ≤ i.val) : lowD c i = 0 := by
    by_contra he
    obtain ⟨w,hw,_⟩ := positiveD (Nat.pos_of_ne_zero he)
    exact (not_lt_of_ge h) (hc.1 (i,w) hw).1
  refine ⟨supp,⟨?_,.inl (supp 125 (by decide))⟩,hc.2.trans (price_le _)⟩
  intro i
  by_cases h : 0 < lowD c i
  · obtain ⟨w,hw,e⟩ := positiveD h
    rw [e]
    exact (hc.1 (i,w) hw).2
  · omega

theorem low_agree {x y : Word} {c : Cell} (hx : Holds x (req c)) (hy : Holds y (req c)) :
    Agree x y (lowD c) := by
  intro i k hk
  obtain ⟨w,hw,e⟩ := positiveD (Nat.zero_lt_of_lt hk)
  rw [e] at hk
  exact (fixedPrefix hx hw hk).trans (fixedPrefix hy hw hk).symm

abbrev Index := Std.HashMap (List ℕ) ℕ
def indexRows (rows : Array Cell) : Index := Id.run do
  let mut m : Index := {}
  for j in [:rows.size] do
    m := m.insert (pattern (lowD rows[j]!)) j
  return m

structure Data where
  rows : Array Cell
  plans : Array Cell
  tree : Array (List ℕ)
  index : Index

def plan (D : Data) (i : I) := D.plans[i.val]?.getD []
def row (D : Data) (j : ℕ) := D.rows[j]?.getD []
def lowCheck (D : Data) (j : ℕ) :=
  proper (row D j) && (D.index[(pattern (lowD (row D j)))]? == some j)

def axis (n : ℕ) : I := ⟨n%127,Nat.mod_lt n (by decide)⟩
def arity (i : I) (k : ℕ) := if k = cut i then width i else 2 ^ wt i
def contains (facts : List Fact) (c : Cell) := (req c).all fun f => facts.contains f

def verify (D : Data) : ℕ → ℕ → List Fact → Bool
  | 0,_,_ => false
  | n+1,j,facts =>
    match D.tree[j]?.getD [] with
    | op::k::kids =>
      if op = 0 then lowCheck D k && contains facts (row D k)
      else if op = 1 then ready (axis k) (plan D (axis k)) && contains facts (plan D (axis k))
      else
        let i := axis (op-2)
        (List.range (arity i k)).all fun b =>
          verify D n (kids[b]?.getD 0) ((i,k,b)::facts)
    | _ => false

theorem holds_of_contains {x : Word} {facts : List Fact} {c : Cell}
    (h : Holds x facts) (ok : contains facts c = true) : Holds x (req c) := by
  intro f hf
  exact h f (by simpa using List.all_eq_true.mp ok f hf)

def Hit (D : Data) (x : Word) :=
  (∃ j, lowCheck D j = true ∧ Holds x (req (row D j))) ∨
  (∃ p, ready p (plan D p) = true ∧ Target (plan D p) x)

theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by simpa using h

theorem walk {D : Data} {x : Word} (hx : Profile x) {n j facts}
    (ok : verify D n j facts = true) (h : Holds x facts) : Hit D x := by
  induction n generalizing j facts with
  | zero => contradiction
  | succ n ih =>
    rw [verify] at ok
    split at ok
    · rename_i op k kids _
      split at ok
      · obtain ⟨a,b⟩ := both ok
        exact .inl ⟨k,a,holds_of_contains h b⟩
      split at ok
      · obtain ⟨a,b⟩ := both ok
        exact .inr ⟨axis k,a,hx,holds_of_contains h b⟩
      let i := axis (op-2)
      have l : x i k < arity i k := by
        unfold arity
        split
        · subst k; unfold width; have := hx.2 i; omega
        · exact hx.1 _ _
      apply ih (List.all_eq_true.mp ok _ (List.mem_range.mpr l))
      intro f hf
      rcases List.mem_cons.mp hf with rfl|h'
      · rfl
      · exact h f h'
    · contradiction
end BinaryCover
