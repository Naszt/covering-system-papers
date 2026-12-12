import Prefix48
namespace Cover48.Body
set_option maxHeartbeats 4000000

def Miss (i : Nat) (x : Nat → Int) := NoRow i x ∧ Early i x

theorem link {i : Nat} (hi : i < 18849) :
    ((node i).arrow = true → ((node i).p,0,-1) ∈ prefs i) ∧
    ∀ d c, (d,c) ∈ (node i).edges.toList → ∀ u ∈ prefs c,
      ((node i).arrow = true → u.1 ≠ (node i).p) ∧
      prepend (node i).p d u ∈ prefs i := by
  have h : links i = true := links_ok ⟨i,hi⟩
  simp only [links,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    List.contains_iff_mem,List.all_eq_true,bne_iff_ne] at h
  refine ⟨fun e => h.1.resolve_left (by simp [e]),?_⟩
  intro d c he u hu
  have t := h.2 (d,c) he u hu
  exact ⟨fun e => t.1.resolve_left (by simp [e]),t.2⟩

theorem limit_of_early {i k : Nat} {x : Nat → Int} (hi : i < 18849)
    (early : Early i x) (ha : (node i).arrow = true)
    (div : ((node i).p:Int)^k ∣ x (node i).p + 1) :
    k < cap (node i).p := by
  apply Classical.byContradiction
  intro h
  apply early _ ((link hi).1 ha)
  simp only [Nat.zero_add,Int.sub_neg]
  have le : cap (node i).p ≤ k := by omega
  have sub := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow (node i).p le)
  rw [Int.natCast_pow,Int.natCast_pow] at sub
  exact Int.dvd_trans sub div

theorem follow_sum {i d c : Nat} {x : Nat → Int} (hi : i < 18849) (hn : 2 ≤ i)
    (edge : (d,c) ∈ (node i).edges.toList) (hs : (node i).p = 0)
    (miss : Miss i x) : Miss c x := by
  have na : (node i).arrow = true → False := fun e => (facts hi).2.2.1 e hs
  constructor
  · intro j hj trace
    obtain ⟨t,ht,eq⟩ := row_lift (k := 0) hi hn edge (fun _ => rfl)
      (fun e => False.elim (na e)) hj
    apply miss.1 t ht
    rw [eq,emitWord,if_pos hs]
    exact trace
  · intro u hu dv
    have mem := ((link hi).2 d c edge u hu).2
    rw [prepend, if_neg (by simp [hs])] at mem
    exact miss.2 u mem dv

theorem follow_digit {i p d c k : Nat} {x y : Nat → Int} (hi : i < 18849) (hn : 2 ≤ i)
    (edge : (d,c) ∈ (node i).edges.toList) (hp : (node i).p = p)
    (hd : d < p) (hk : (node i).arrow = false → k = 0)
    (step : x p + 1 = (p:Int)^k * ((d:Int)+1 + p*y p))
    (other : ∀ q, q ≠ p → x q = y q) (miss : Miss i x) : Miss c y := by
  subst p
  let p := (node i).p
  have nz : (node i).p ≠ 0 := by omega
  have mem := (facts hi).2.1.resolve_left nz
  constructor
  · intro j hj trace
    have bound := fun ha => limit_of_early (k := k) hi miss.2 ha ⟨_,step⟩
    obtain ⟨t,ht,eq⟩ := row_lift hi hn edge hk bound hj
    apply miss.1 t ht
    rw [eq,emitWord,if_neg nz]
    apply Trace.step mem.1 hd _ other trace
    have pos : 0 < p^k := Nat.pow_pos (by unfold p; omega)
    rw [Int.natCast_add, Int.natCast_sub (show 1 ≤ p^k from pos),
      Int.natCast_mul,Int.natCast_pow,Int.natCast_pow,Int.pow_succ,
      Int.mul_comm (d:Int), Int.mul_assoc]
    rw [Int.mul_add,Int.mul_add,Int.mul_one] at step
    dsimp [p] at *
    omega
  · intro u hu dv
    obtain ⟨na,m⟩ := (link hi).2 d c edge u hu
    apply miss.2 _ m
    by_cases e : u.1 = (node i).p
    · have zero := hk (by cases h : (node i).arrow <;> first | rfl | exact False.elim (na h e))
      rw [zero,Int.pow_zero,Int.one_mul] at step
      rw [prepend,if_pos ⟨e,nz⟩]
      rw [e] at dv
      have h := Int.mul_dvd_mul_left ((node i).p:Int) dv
      rw [← Int.pow_succ',Int.mul_sub] at h
      simp only
      rw [show u.2.1 + 1 + cap (node i).p = u.2.1 + cap (node i).p + 1 by omega]
      rw [show x (node i).p - ((d:Int) + (node i).p * u.2.2) =
        (node i).p * y (node i).p - (node i).p * u.2.2 by omega]
      exact h
    · rw [prepend,if_neg (fun h => e h.1),other _ e]
      exact dv

end Cover48.Body