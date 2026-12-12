import BoxProof
namespace Cover48.Body
set_option maxHeartbeats 4000000

theorem represented {i : Nat} {v : Profile} (w : Walk i v) (n : Nat) (hi : i < n) :
    ∃ b ∈ boxes n i, Inside b v := by
  induction w generalizing n with
  | unit =>
    cases n with
    | zero => omega
    | succ n => exact ⟨blank,by simp [boxes],blank_inside⟩
  | @step i c k v h hc hk child ih =>
    cases n with
    | zero => omega
    | succ n =>
      have ne : i ≠ 1 := by
        intro e
        rw [e,base_one.1] at hc
        contradiction
      have lt := ((facts h).2.2.2 c hc).1
      obtain ⟨b,hb,inside⟩ := ih n (by omega)
      rw [boxes,if_neg ne]
      exact ⟨_,List.mem_map_of_mem (List.mem_flatMap.mpr ⟨c,hc,hb⟩),inside_extend hk inside⟩

theorem disjoint_roots {s : List Nat} {n : Nat}
    (lt : ∀ i ∈ s, i < n) (ok : (s.flatMap (boxes n)).Pairwise Disj) :
    ∀ i ∈ s, ∀ j ∈ s, ∀ v, Walk i v → Walk j v → i = j := by
  induction s with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons,List.pairwise_append] at ok
    rw [List.forall_mem_cons] at lt
    have no (j : Nat) (hj : j ∈ is) (v : Profile) (x : Walk i v) (y : Walk j v) :
        False := by
      obtain ⟨a,ha,u⟩ := represented x n lt.1
      obtain ⟨b,hb,w⟩ := represented y n (lt.2 j hj)
      exact ok.2.2 a ha b (List.mem_flatMap.mpr ⟨j,hj,hb⟩) v u w
    intro c hc d hd v x y
    rcases List.mem_cons.mp hc with rfl|hc' <;> rcases List.mem_cons.mp hd with rfl|hd'
    · rfl
    · exact False.elim (no _ hd' v x y)
    · exact False.elim (no _ hc' v y x)
    · exact ih lt.2 ok.2.1 c hc' d hd' v x y

theorem clean_boxes (i n : Nat) (hi : i < 18849) (lt : i < n)
    (ok : (boxes n i).Pairwise Disj) : Clean i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases one : i = 1
    · exact base_safe.clean _ (by simp [one])
    rw [boxes,if_neg one,List.pairwise_map] at ok
    have sub : ((kids i).flatMap (boxes n)).Pairwise Disj := by
      apply ok.imp
      intro a b h v x y
      exact h (pushDepth (node i).p 0 v) (inside_extend (fun _ => rfl) x)
        (inside_extend (fun _ => rfl) y)
    have smaller (c : Nat) (hc : c ∈ kids i) : c < n := by
      have := ((facts hi).2.2.2 c hc).1
      omega
    refine .mk (disjoint_roots smaller sub) ?_
    intro c hc
    have lc := ((facts hi).2.2.2 c hc).1
    exact ih c (by omega) (smaller c hc) ((List.pairwise_flatMap.mp sub).1 c hc)

theorem low_safe : Safe low := by
  have sub := (audit_sound lowBoxes {} low_checked.2).1
  have smaller (i : Nat) (h : i ∈ low) : i < 18849 := by
    have hi : rootId < 18849 := by rw [layout.2.1]; decide
    exact Nat.lt_trans (((facts hi).2.2.2 i (List.mem_filter.mp h).1).1) hi
  exact ⟨fun i h => clean_boxes i _ (smaller i h) (smaller i h)
    ((List.pairwise_flatMap.mp sub).1 i h),disjoint_roots smaller sub⟩

theorem depth_separated : DepthSeparated := depth_of_low low_safe

theorem body_injective : Separated := separated_of_depth depth_separated

#print axioms body_injective
end Cover48.Body