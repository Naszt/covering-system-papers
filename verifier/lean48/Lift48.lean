import Index48
import Digits
namespace Cover48.Body
set_option maxHeartbeats 4000000

def cuts := limits nodes
def cap (p : Nat) := cuts[p]?.getD 0
def NoRow (i : Nat) (x : Nat → Int) : Prop :=
  ∀ r, r < (fam i).size → ¬Trace ((fam i).pick r 0) x

theorem join_left {a b : Family} {r : Nat} (h : r < a.size) (k : Nat) :
    r < (join a b).size ∧ (join a b).pick r k = a.pick r k := by
  have ha : a.size ≠ 0 := by omega
  by_cases hb : b.size = 0
  · simp [join,ha,hb,h]
  · simp [join,ha,hb,h]; omega

theorem join_right {a b : Family} {r : Nat} (h : r < b.size) (k : Nat) :
    ∃ t, t < (join a b).size ∧ (join a b).pick t k = b.pick r k := by
  have hb : b.size ≠ 0 := by omega
  by_cases ha : a.size = 0
  · exact ⟨r,by simp [join,ha,h]⟩
  · refine ⟨a.size+r,?_⟩
    simp [join,ha,hb,h]; omega

theorem fork_lift (f : Nat → Family) {p d c k j : Nat} (hp : p = 0 ∨ p ∈ alphabet)
    (zero : p = 0 → k = 0) {es : List (Nat × Nat)} (edge : (d,c) ∈ es)
    (hj : j < (f c).size) :
    ∃ t, t < (forks p f es).size ∧
      (forks p f es).pick t k = emitWord p d k ((f c).pick j 0) := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    let a := if p == 0 then f v else digit p u (f v)
    change ∃ t, t < (join a (forks p f es)).size ∧ (join a (forks p f es)).pick t k = _
    rcases List.mem_cons.mp edge with he|he
    · cases he
      have ha : j < a.size := by
        by_cases h : p = 0
        · simpa [a,h] using hj
        · simpa [a,h,digit,hp.resolve_left h] using hj
      obtain ⟨lt,e⟩ := join_left (b := forks p f es) ha k
      refine ⟨j,lt,e.trans ?_⟩
      by_cases z : p = 0
      · simp [a,z,zero z,emitWord]
      · simp [a,z,digit,hp.resolve_left z,emitWord]
    · obtain ⟨r,lt,e⟩ := ih he
      obtain ⟨t,ht,eq⟩ := join_right (a := a) lt k
      exact ⟨t,ht,eq.trans e⟩

theorem layer_lift {a : Family} {k n r : Nat} (h : k < n) (lt : r < a.size) :
    ∃ t, t < (layers n a).size ∧ (layers n a).pick t 0 = a.pick r k := by
  have pos : 0 < a.size := by omega
  refine ⟨a.size*k+r,?_,?_⟩
  · apply (Nat.div_lt_iff_lt_mul pos).mp
    rw [Nat.mul_add_div pos,Nat.div_eq_of_lt lt,Nat.add_zero]
    exact h
  · simp [layers,Nat.mod_eq_of_lt lt,Nat.mul_add_div pos,Nat.div_eq_of_lt lt]

theorem row_lift {i c d k j : Nat} (hi : i < 18849) (hn : 2 ≤ i)
    (edge : (d,c) ∈ (node i).edges.toList)
    (hk : (node i).arrow = false → k = 0)
    (bound : (node i).arrow = true → k < cap (node i).p)
    (hj : j < (fam c).size) :
    ∃ t, t < (fam i).size ∧
      (fam i).pick t 0 = emitWord (node i).p d k ((fam c).pick j 0) := by
  obtain ⟨_,hp,ha,ch⟩ := facts hi
  have hc : c ∈ kids i := List.mem_map_of_mem (f := Prod.snd) edge
  have eqc : below i c = fam c := if_pos (ch c hc).1
  have zero : (node i).p = 0 → k = 0 := by
    intro z
    cases e : (node i).arrow with
    | true => exact False.elim (ha e z)
    | false => exact hk e
  obtain ⟨r,lt,e⟩ := fork_lift (below i) (hp.imp_right And.left) zero edge
    (show j < (below i c).size by rw [eqc]; exact hj)
  rw [eqc] at e
  rw [fam_eq hi,buildAt,if_neg (by omega)]
  change ∃ t, t < (if (node i).arrow then layers (cap (node i).p) (groupAt i) else groupAt i).size ∧
    (if (node i).arrow then layers (cap (node i).p) (groupAt i) else groupAt i).pick t 0 = _
  change r < (groupAt i).size at lt
  change (groupAt i).pick r k = _ at e
  cases ht : (node i).arrow with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rw [hk ht] at e ⊢
    exact ⟨r,lt,e⟩
  | true =>
    simp only [if_true]
    obtain ⟨s,hs,es⟩ := layer_lift (bound ht) lt
    exact ⟨s,hs,es.trans e⟩

theorem root_noRow {x : Int} (h : ∀ i, ¬Trace (path i) (fun _ => x)) :
    NoRow rootId (fun _ => x) := by
  intro i hi
  rw [← root_fam,bounds.1] at hi
  rw [← root_fam]
  exact h ⟨i,hi⟩

theorem unit_hit {x : Nat → Int} (h : NoRow 1 x) : False := by
  have e : fam 1 = unit := fam_eq (by decide)
  unfold NoRow at h
  rw [e] at h
  exact h 0 (by decide) (Trace.done x)
end Cover48.Body