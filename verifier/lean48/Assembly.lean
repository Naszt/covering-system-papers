import Tails
namespace Cover48
open Std.Sat
set_option maxHeartbeats 4000000

theorem extra_lower (i : Fin 145) (d : Fin 491) :
    48 ≤ (extra (entry i) d).m := by
  have h := (pairwise i i).1
  have hp := Nat.pow_pos (n := (entry i).len + tailDepth (entry i) d)
    (Nat.lt_trans (by decide : 0 < 1) h)
  unfold extra
  simp only
  omega

theorem extra_unique (i j : Fin 145) (d e : Fin 491)
    (he : (extra (entry i) d).m = (extra (entry j) e).m) : i = j ∧ d = e := by
  let a := (entry i).len + tailDepth (entry i) d
  let b := (entry j).len + tailDepth (entry j) e
  have eq : (entry i).p ^ a = (entry j).p ^ b :=
    Nat.mul_right_cancel (by decide : 0 < 491) he
  obtain ⟨hp,hg,_⟩ := pairwise i j
  have same : (entry i).p = (entry j).p := by
    apply Classical.byContradiction
    intro h
    have cop : Nat.Coprime (entry i).p (entry j).p := hg h
    have one := ((cop.pow_left a).pow_right b).eq_one_of_dvd (by rw [eq]; exact Nat.dvd_refl _)
    have ha : 0 < a := by unfold a tailDepth; omega
    have gt := Nat.pow_lt_pow_right hp ha
    rw [Nat.pow_zero,one] at gt
    exact (Nat.lt_irrefl _ gt)
  rw [← same] at eq
  have ab : a = b := by
    rcases Nat.lt_trichotomy a b with h|h|h
    · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right hp h)) eq)
    · exact h
    · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right hp h)) eq.symm)
  unfold a b tailDepth at ab
  rcases Nat.lt_trichotomy i.val j.val with lt|eqv|gt
  · obtain ⟨_,_⟩ := (pairwise i j).2.2 lt same
    omega
  · have ij := Fin.ext eqv
    subst j
    exact ⟨rfl,by omega⟩
  · obtain ⟨_,_⟩ := (pairwise j i).2.2 gt same.symm
    omega

def bodySize := total - 145*491

structure BodyEncoding (f : CNF Nat) where
  row : Fin bodySize → Row
  lower : ∀ i, 48 ≤ (row i).m
  witness : ∃ i, (row i).m = 48 ∧ (row i).a = 22
  separate : ∀ i j, (row i).m = (row j).m → i = j
  fresh : ∀ i, ¬491 ∣ (row i).m
  encode : ∀ x : Int, 0 ≤ x → (∀ i, ¬Hit (row i) x) →
    (∀ j, ¬Late (entry j) x) → ∃ a, f.eval a = true

namespace BodyEncoding
variable {f : CNF Nat} (b : BodyEncoding f)

theorem size_eq : total = bodySize + 145*491 := by decide

def front (i : Fin bodySize) : Fin total := ⟨i,by have := size_eq; omega⟩
def back (i : Fin 145) (d : Fin 491) : Fin total :=
  ⟨bodySize + 491*i.val + d.val,by have := size_eq; omega⟩

def allRows (t : Fin total) : Row :=
  if h : t.val < bodySize then b.row ⟨t,h⟩
  else extra (entry ⟨(t.val-bodySize)/491,by have := size_eq; omega⟩)
             ⟨(t.val-bodySize)%491,by omega⟩

theorem at_front (i : Fin bodySize) : b.allRows (front i) = b.row i := by
  simp [allRows,front,i.isLt]

theorem at_back (i : Fin 145) (d : Fin 491) :
    b.allRows (back i d) = extra (entry i) d := by
  unfold allRows back
  simp only
  split
  · omega
  · apply congr
    · apply congrArg extra
      apply congrArg entry
      apply Fin.ext
      simp only
      omega
    · apply Fin.ext
      simp only
      omega

theorem cases_rows (t : Fin total) :
    (∃ i, t = front i) ∨ (∃ i d, t = back i d) := by
  have := size_eq
  by_cases h : t.val < bodySize
  · exact .inl ⟨⟨t,h⟩,rfl⟩
  · refine .inr ⟨⟨(t.val-bodySize)/491,by omega⟩,⟨(t.val-bodySize)%491,by omega⟩,?_⟩
    apply Fin.ext
    simp only [back]
    omega

theorem disjoint (i : Fin bodySize) (j : Fin 145) (d : Fin 491) :
    (b.allRows (front i)).m ≠ (b.allRows (back j d)).m := by
  rw [b.at_front,b.at_back]
  intro h
  apply b.fresh i
  rw [h]
  exact Nat.dvd_mul_left _ _

def close : Encoding f total where
  r := b.allRows
  start := entry
  tail := back
  body t := t.val < bodySize
  lower := by
    intro t
    rcases cases_rows t with ⟨i,rfl⟩ | ⟨i,d,rfl⟩
    · rw [b.at_front]; exact b.lower i
    · rw [b.at_back]; exact extra_lower i d
  witness := by
    obtain ⟨i,h⟩ := b.witness
    exact ⟨front i, by rw [b.at_front]; exact h⟩
  separate := by
    intro s t h
    rcases cases_rows s with ⟨i,rfl⟩ | ⟨i,d,rfl⟩ <;>
      rcases cases_rows t with ⟨j,rfl⟩ | ⟨j,e,rfl⟩
    · rw [b.at_front,b.at_front] at h
      exact congrArg front (b.separate i j h)
    · exact False.elim (b.disjoint i j e h)
    · exact False.elim (b.disjoint j i d h.symm)
    · rw [b.at_back,b.at_back] at h
      obtain ⟨rfl,rfl⟩ := extra_unique i j d e h
      rfl
  crt := by intro i d; rw [b.at_back]; exact extra_fits i d
  encode := by
    intro x hx hm
    apply b.encode x hx
    intro i
    rw [← b.at_front]
    exact hm (front i) i.isLt

#print axioms close
end BodyEncoding
end Cover48