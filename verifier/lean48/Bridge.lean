import Std
import Std.Sat.CNF.Basic

namespace Cover48
open Std.Sat

structure Row where
  m : Nat
  a : Int

def Hit (r : Row) (x : Int) := x % (r.m : Int) = r.a % (r.m : Int)

structure Start where
  p : Nat
  len : Nat
  value : Int
  rank : Nat
  count : Nat
  lt : rank < count

def Start.power (s : Start) (k : Nat) := s.p ^ (s.len+k)
def Start.base (s : Start) := s.value - (s.p : Int)^s.len
def Late (s : Start) (x : Int) :=
  (↑(s.power (491*s.count)) : Int) ∣ x - s.base

def tailDepth (s : Start) (d : Fin 491) := 491*s.rank + d.val + 1
def Fits (s : Start) (d : Fin 491) (r : Row) : Prop :=
  let b := s.power (tailDepth s d)
  r.m = Nat.lcm b 491 ∧ (↑b : Int) ∣ r.a - s.base ∧
    (491 : Int) ∣ r.a - (d.val : Int)

theorem late_hit (s : Start) (x : Int) (h : Late s x)
    (rows : Fin 491 → Row) (crt : ∀ d, Fits s d (rows d)) :
    ∃ d, Hit (rows d) x := by
  let d : Fin 491 := ⟨(x % 491).toNat, by omega⟩
  let b := s.power (tailDepth s d)
  obtain ⟨hm, hb, hq⟩ := crt d
  have e : tailDepth s d ≤ 491 * s.count := by
    unfold tailDepth
    have := s.lt
    omega
  have div : b ∣ s.power (491*s.count) := Nat.pow_dvd_pow s.p (Nat.add_le_add_left e _)
  have hx := Int.dvd_trans (Int.natCast_dvd_natCast.mpr div) h
  have hp : (b : Int) ∣ x - (rows d).a := by
    have := Int.dvd_sub hx hb
    rw [show x - (rows d).a = x - s.base - ((rows d).a - s.base) by omega]
    exact this
  have hd : (d.val : Int) = x % 491 := by simp [d, Int.toNat_of_nonneg (Int.emod_nonneg x (by decide : (491:Int) ≠ 0))]
  have hxd : (491 : Int) ∣ x - (d.val : Int) := by
    rw [hd, Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    simp
  have hz := Int.dvd_sub hxd hq
  have h491 : ((491:Nat):Int) ∣ x - (rows d).a := by
    rw [show x - (rows d).a = x - (d.val : Int) - ((rows d).a - (d.val : Int)) by omega]
    exact hz
  refine ⟨d, ?_⟩
  unfold Hit
  rw [hm, Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero,
      Int.ofNat_dvd_left]
  rw [Int.ofNat_dvd_left] at hp h491
  exact Nat.lcm_dvd hp h491

def DistinctCover (n : Nat) : Prop :=
  ∃ r : Fin n → Row,
    (∀ i, 48 ≤ (r i).m) ∧
    (∃ i, (r i).m = 48 ∧ (r i).a = 22) ∧
    (∀ i j, (r i).m = (r j).m → i = j) ∧
    ∀ x : Int, ∃ i, Hit (r i) x

-- Obligations at the boundary between the concrete data and integer semantics.
structure Encoding (f : CNF Nat) (n : Nat) where
  r : Fin n → Row
  start : Fin 145 → Start
  tail : Fin 145 → Fin 491 → Fin n
  body : Fin n → Prop
  lower : ∀ i, 48 ≤ (r i).m
  witness : ∃ i, (r i).m = 48 ∧ (r i).a = 22
  separate : ∀ i j, (r i).m = (r j).m → i = j
  crt : ∀ j d, Fits (start j) d (r (tail j d))
  encode : ∀ x : Int, 0 ≤ x → (∀ i, body i → ¬Hit (r i) x) →
    (∀ j, ¬Late (start j) x) → ∃ a, f.eval a = true

private theorem common {n : Nat} (m : Fin n → Nat) (pos : ∀ i, 0 < m i) :
    ∃ k : Nat, 0 < k ∧ ∀ i, m i ∣ k := by
  induction n with
  | zero => exact ⟨1, by decide, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨k,hk,h⟩ := ih (fun i => m i.succ) (fun i => pos i.succ)
    refine ⟨m 0*k, Nat.mul_pos (pos 0) hk, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact Nat.dvd_mul_right _ _
    | succ j => exact Nat.dvd_trans (h j) (Nat.dvd_mul_left _ _)

theorem hits_of_encoding {f : CNF Nat} {n : Nat} (u : f.Unsat) (e : Encoding f n) :
    ∀ x : Int, ∃ i, Hit (e.r i) x := by
  intro x
  obtain ⟨k,hk,h⟩ := common (fun i => (e.r i).m) (fun i => Nat.lt_of_lt_of_le (by decide) (e.lower i))
  let y := x % (k : Int)
  have nonneg : 0 ≤ y := Int.emod_nonneg x (by omega)
  suffices ∃ i, Hit (e.r i) y by
    obtain ⟨i,hi⟩ := this
    unfold Hit at hi
    unfold y at hi
    rw [Int.emod_emod_of_dvd x (Int.natCast_dvd_natCast.mpr (h i))] at hi
    exact ⟨i,hi⟩
  apply Classical.byContradiction
  intro miss
  have early : ∀ j, ¬Late (e.start j) y := by
    intro j hj
    obtain ⟨d,hd⟩ := late_hit _ y hj (fun d => e.r (e.tail j d)) (e.crt j)
    exact miss ⟨e.tail j d,hd⟩
  obtain ⟨a,ha⟩ := e.encode y nonneg (fun i _ hi => miss ⟨i,hi⟩) early
  exact Bool.noConfusion ((u a).symm.trans ha)

theorem transfer {f : CNF Nat} {n : Nat} (u : f.Unsat) (e : Encoding f n) :
    DistinctCover n :=
  ⟨e.r,e.lower,e.witness,e.separate,hits_of_encoding u e⟩

end Cover48
