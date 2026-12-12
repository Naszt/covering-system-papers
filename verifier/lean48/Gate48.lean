import Tape48
namespace Cover48.Body
open Replay

def Gate (t : Tape) (i : Nat) (s : Pos) : Prop :=
  ∃ x, Miss i x ∧ ∀ p ∈ alphabet, (mask i).testBit p = true → t.agree p (cursor s p) (x p)

theorem root_gate {x : Int} (hx : 0 ≤ x) (miss : ∀ i, ¬Trace (path i) (fun _ => x))
    (early : ∀ j, ¬Late (entry j) x) : Gate (tape x.toNat) rootId [] := by
  refine ⟨fun _ => x,⟨root_noRow miss,initially early⟩,?_⟩
  intro p hp _
  have h := (tape x.toNat).start (axesOK p hp).1 0
  change (tape x.toNat).agree p (0,0) (↑x.toNat) at h
  rw [Int.toNat_of_nonneg hx] at h
  exact h

theorem gate_project {t : Tape} {i : Nat} {s r : Pos} (g : Gate t i s)
    (h : checkPos i s r = true) : Gate t i r := by
  obtain ⟨x,m,a⟩ := g
  exact ⟨x,m,fun p hp z => (checkPos_sound h z) ▸ a p hp z⟩

theorem live_parent {i d c q : Nat} (hi : i < 18849) (e : (d,c) ∈ (node i).edges.toList)
    (live : (mask c).testBit q = true) : (mask i).testBit q = true := by
  have hc : c ∈ kids i := List.mem_map_of_mem (f := Prod.snd) e
  have h := congrArg (fun n : Nat => n.testBit q) (((facts hi).2.2.2 c hc).2.1)
  simpa [Nat.testBit_or,live] using h.symm

theorem gate_sum {t : Tape} {i c d : Nat} {s : Pos} (g : Gate t i s)
    (hi : i < 18849) (hn : 2 ≤ i) (e : (d,c) ∈ (node i).edges.toList)
    (hs : (node i).p = 0) : Gate t c s := by
  obtain ⟨x,m,a⟩ := g
  exact ⟨x,follow_sum hi hn e hs m,fun q h l => a q h (live_parent hi e l)⟩

theorem gate_digit {t : Tape} {i c d k p : Nat} {s : Pos} {z : Cursor} {y : Int}
    (g : Gate t i s) (hi : i < 18849) (hn : 2 ≤ i) (e : (d,c) ∈ (node i).edges.toList)
    (hp : (node i).p = p) (hd : d < p) (hk : (node i).arrow = false → k = 0)
    (step : ∀ x, t.agree p (cursor s p) x →
      x+1 = (p:Int)^k * ((d:Int)+1 + p*y)) (hy : t.agree p z y) :
    Gate t c (setPos s p z) := by
  obtain ⟨x,m,a⟩ := g
  have facts' := (facts hi).2.1
  rw [hp] at facts'
  obtain ⟨mem,bit⟩ := facts'.resolve_left (by omega)
  let Y := fun q => if p = q then y else x q
  have mm : Miss c Y := follow_digit hi hn e hp hd hk (by
    simpa [Y] using step (x p) (a p mem bit)) (fun q ne => by simp [Y,Ne.symm ne]) m
  refine ⟨Y,mm,?_⟩
  intro q h l
  rw [cursor_set]
  by_cases he : p = q
  · subst q
    simpa [Y] using hy
  · simpa [Y,he] using a q h (live_parent hi e l)

theorem gate_repeat {t : Tape} {i c d p j u : Nat} {s : Pos}
    (g : Gate t i s) (hi : i < 18849) (hn : 2 ≤ i) (e : (d,c) ∈ (node i).edges.toList)
    (hp : (node i).p = p) (hd : d+1 = p) (cur : cursor s p = (j,u))
    (more : u < t.len p j) :
    Gate t c (setPos s p (j,u+1)) := by
  let b := (t.digit p j:Int)+1+p*t.val p (j+1)
  let y := (p:Int)^(t.len p j - (u+1))*b-1
  apply gate_digit (k := 0) (y := y) g hi hn e hp (by omega) (fun _ => rfl)
  · intro x h
    rw [cur] at h
    have eq : x+1 = (p:Int)^(t.len p j-u)*b := h.2
    rw [eq,show t.len p j-u = (t.len p j-(u+1))+1 by omega,Int.pow_succ',
      Int.mul_assoc,Int.pow_zero,Int.one_mul]
    unfold y
    rw [Int.mul_sub,Int.mul_one]
    omega
  · exact ⟨more,by change y+1 = (p:Int)^(t.len p j - (u+1))*b; unfold y; omega⟩

theorem gate_exit {t : Tape} {i c d p j u : Nat} {s : Pos}
    (g : Gate t i s) (hi : i < 18849) (hn : 2 ≤ i) (e : (d,c) ∈ (node i).edges.toList)
    (hp : (node i).p = p) (big : 1 < p) (cur : cursor s p = (j,u))
    (stop : (node i).arrow = false → ¬ u < t.len p j)
    (exit : t.digit p j = d) : Gate t c (setPos s p (j+1,0)) := by
  have hd := t.small p j big
  apply gate_digit (k := t.len p j-u) g hi hn e hp (by omega)
    (fun h => Nat.sub_eq_zero_of_le (Nat.le_of_not_lt (stop h))) _ (t.start big (j+1))
  intro x h
  rw [cur] at h
  rw [← exit]
  exact h.2

#print axioms gate_exit
end Cover48.Body