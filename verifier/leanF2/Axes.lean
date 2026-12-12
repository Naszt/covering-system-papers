import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

open Polynomial
namespace BinaryCover
abbrev R := Polynomial (ZMod 2)
abbrev I := Fin 127

def wt (i : I) : ℕ :=
  if i.val < 2 then 1 else if i.val < 3 then 2 else if i.val < 5 then 3 else
  if i.val < 8 then 4 else if i.val < 14 then 5 else if i.val < 23 then 6 else
  if i.val < 41 then 7 else if i.val < 71 then 8 else 9

-- Low coefficient first. The leading one is implicit in the table.
def table : Array (List Bool) := #[
  [false],
  [true],
  [true,true],
  [true,true,false],
  [true,false,true],
  [true,true,false,false],
  [true,false,false,true],
  [true,true,true,true],
  [true,false,true,false,false],
  [true,false,false,true,false],
  [true,true,true,true,false],
  [true,true,true,false,true],
  [true,true,false,true,true],
  [true,false,true,true,true],
  [true,true,false,false,false,false],
  [true,false,false,true,false,false],
  [true,true,true,false,true,false],
  [true,true,false,true,true,false],
  [true,false,false,false,false,true],
  [true,true,true,false,false,true],
  [true,false,true,true,false,true],
  [true,true,false,false,true,true],
  [true,false,true,false,true,true],
  [true,true,false,false,false,false,false],
  [true,false,false,true,false,false,false],
  [true,true,true,true,false,false,false],
  [true,false,false,false,true,false,false],
  [true,false,true,true,true,false,false],
  [true,true,true,false,false,true,false],
  [true,true,false,true,false,true,false],
  [true,false,false,true,true,true,false],
  [true,true,true,true,true,true,false],
  [true,false,false,false,false,false,true],
  [true,true,false,true,false,false,true],
  [true,true,false,false,true,false,true],
  [true,false,true,false,true,false,true],
  [true,false,true,false,false,true,true],
  [true,true,true,true,false,true,true],
  [true,false,false,false,true,true,true],
  [true,true,true,false,true,true,true],
  [true,false,true,true,true,true,true],
  [true,true,false,true,true,false,false,false],
  [true,false,true,true,true,false,false,false],
  [true,true,false,true,false,true,false,false],
  [true,false,true,true,false,true,false,false],
  [true,false,false,true,true,true,false,false],
  [true,true,true,true,true,true,false,false],
  [true,false,true,true,false,false,true,false],
  [true,true,true,true,true,false,true,false],
  [true,true,false,false,false,true,true,false],
  [true,false,true,false,false,true,true,false],
  [true,false,false,true,false,true,true,false],
  [true,false,false,false,true,true,true,false],
  [true,true,true,false,true,true,true,false],
  [true,true,false,true,true,true,true,false],
  [true,true,true,false,false,false,false,true],
  [true,true,false,true,false,false,false,true],
  [true,false,true,true,false,false,false,true],
  [true,true,true,true,true,false,false,true],
  [true,true,false,false,false,true,false,true],
  [true,false,false,true,false,true,false,true],
  [true,false,false,false,true,true,false,true],
  [true,false,true,true,true,true,false,true],
  [true,true,false,false,false,false,true,true],
  [true,true,true,true,false,false,true,true],
  [true,true,true,false,true,false,true,true],
  [true,false,true,true,true,false,true,true],
  [true,true,true,false,false,true,true,true],
  [true,true,false,false,true,true,true,true],
  [true,false,true,false,true,true,true,true],
  [true,false,false,true,true,true,true,true],
  [true,true,false,false,false,false,false,false,false],
  [true,false,false,false,true,false,false,false,false],
  [true,true,true,false,true,false,false,false,false],
  [true,true,false,true,true,false,false,false,false],
  [true,false,false,false,false,true,false,false,false],
  [true,false,true,true,false,true,false,false,false],
  [true,true,false,false,true,true,false,false,false],
  [true,true,false,true,false,false,true,false,false],
  [true,false,false,true,true,false,true,false,false],
  [true,true,true,true,true,false,true,false,false],
  [true,false,true,false,false,true,true,false,false],
  [true,false,false,true,false,true,true,false,false],
  [true,true,true,true,false,true,true,false,false],
  [true,true,true,false,true,true,true,false,false],
  [true,false,true,true,true,true,true,false,false],
  [true,true,true,false,false,false,false,true,false],
  [true,false,true,false,true,false,false,true,false],
  [true,false,false,true,true,false,false,true,false],
  [true,true,false,false,false,true,false,true,false],
  [true,false,true,false,false,true,false,true,false],
  [true,true,true,true,false,true,false,true,false],
  [true,true,true,false,true,true,false,true,false],
  [true,false,true,true,true,true,false,true,false],
  [true,true,true,true,false,false,true,true,false],
  [true,false,false,false,true,false,true,true,false],
  [true,true,false,true,true,false,true,true,false],
  [true,false,true,false,true,true,true,true,false],
  [true,false,false,true,true,true,true,true,false],
  [true,false,false,false,false,false,false,false,true],
  [true,true,false,false,true,false,false,false,true],
  [true,false,true,false,true,false,false,false,true],
  [true,true,true,true,true,false,false,false,true],
  [true,true,false,false,false,true,false,false,true],
  [true,false,false,false,true,true,false,false,true],
  [true,true,false,true,true,true,false,false,true],
  [true,false,false,true,false,false,true,false,true],
  [true,true,true,true,false,false,true,false,true],
  [true,true,false,true,true,false,true,false,true],
  [true,false,false,false,false,true,true,false,true],
  [true,true,false,true,false,true,true,false,true],
  [true,false,true,true,false,true,true,false,true],
  [true,true,false,false,true,true,true,false,true],
  [true,true,true,true,true,true,true,false,true],
  [true,false,true,false,false,false,false,true,true],
  [true,true,true,true,false,false,false,true,true],
  [true,false,false,false,false,true,false,true,true],
  [true,false,true,false,true,true,false,true,true],
  [true,false,false,true,true,true,false,true,true],
  [true,true,true,false,false,false,true,true,true],
  [true,true,false,true,false,false,true,true,true],
  [true,false,true,true,false,false,true,true,true],
  [true,false,true,false,true,false,true,true,true],
  [true,false,false,true,true,false,true,true,true],
  [true,true,false,false,false,true,true,true,true],
  [true,false,false,true,false,true,true,true,true],
  [true,true,false,true,true,true,true,true,true]]

def bits (i : I) := table[i.val]?.getD []
noncomputable def read : List Bool → R
  | [] => 0
  | b :: l => X * read l + C (if b then 1 else 0)
noncomputable def P (i : I) := read (bits i ++ [true])

theorem shape (l : List Bool) :
    (read (l ++ [true])).Monic ∧ (read (l ++ [true])).natDegree = l.length := by
  induction l with
  | nil => simp [read]
  | cons b t ih =>
    simp only [List.cons_append, read, List.length_cons]
    constructor
    · apply (monic_X.mul ih.1).add_of_left
      apply lt_of_le_of_lt degree_C_le
      rw [degree_mul, degree_X]
      rw [degree_eq_natDegree ih.1.ne_zero, ih.2]
      exact_mod_cast (show 0 < 1 + t.length by omega)
    · rw [natDegree_add_C, natDegree_mul X_ne_zero ih.1.ne_zero, natDegree_X, ih.2, add_comm]

theorem mon (i : I) : (P i).Monic := (shape _).1
theorem deg (i : I) : (P i).natDegree = wt i := by
  have h : ∀ j : I, (bits j).length = wt j := by native_decide
  exact (shape _).2.trans (h i)

def plus : List Bool → List Bool → List Bool
  | [], t => t
  | b::l, [] => b::l
  | b::l, c::t => (b ^^ c) :: plus l t

theorem plus_ok (l t : List Bool) : read (plus l t) = read l + read t := by
  induction l generalizing t with
  | nil => simp [read, plus]
  | cons b l ih =>
    cases t with
    | nil => simp [read, plus]
    | cons c t =>
      have h : (if b ^^ c then 1 else 0 : ZMod 2) =
          (if b then 1 else 0) + (if c then 1 else 0) := by cases b <;> cases c <;> decide
      rw [plus, read, ih, h, map_add, read, read]
      ring

def strip : List Bool → List Bool
  | [] => []
  | b::l => match strip l with
    | [] => if b then [true] else []
    | c::t => b::c::t

theorem strip_ok (l : List Bool) : read (strip l) = read l := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [strip, read, ← ih]
    cases strip t <;> cases b <;> simp [read]

def shift (n : ℕ) (l : List Bool) := List.replicate n false ++ l
theorem shift_ok (n : ℕ) (l : List Bool) : read (shift n l) = X ^ n * read l := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    change read (false :: shift n l) = _
    rw [read, ih, pow_succ']
    simp [mul_assoc]

def cop : ℕ → List Bool → List Bool → Bool
  | 0, _, _ => false
  | n+1, a, b =>
    if b == [true] then true else
    if a.length < b.length then cop n b a else
    cop n (strip (plus a (shift (a.length-b.length) b))) b

theorem cop_ok {a b : List Bool} {n : ℕ} (h : cop n a b = true) :
    IsCoprime (read a) (read b) := by
  induction n generalizing a b with
  | zero => contradiction
  | succ n ih =>
    rw [cop] at h
    split at h
    · rename_i e
      simp [eq_of_beq e, read, isCoprime_one_right]
    split at h
    · exact (ih h).symm
    · have k := ih h
      rw [strip_ok, plus_ok, shift_ok] at k
      exact k.of_add_mul_right_left

theorem pair : Pairwise (fun i j => IsCoprime (P i) (P j)) := by
  have h : ∀ i j : I, i ≠ j → cop 40 (bits i ++ [true]) (bits j ++ [true]) = true := by
    native_decide
  exact fun i j ne => cop_ok (h i j ne)

end BinaryCover
