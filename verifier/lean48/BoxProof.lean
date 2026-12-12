import Boxes
namespace Cover48.Body
set_option maxHeartbeats 4000000

def Inside (b : Box) (v : Profile) : Prop :=
  (∀ q, b.bits.testBit q = decide (v q ≠ 0)) ∧
  ∀ a ∈ b.axes, 0 < a.lo ∧ a.lo ≤ v a.p ∧ (a.ray = false → v a.p = a.lo)

def Disj (b c : Box) : Prop := ∀ v, Inside b v → Inside c v → False

theorem blank_inside : Inside blank (fun _ => 0) := by simp [blank,Inside]

theorem inside_extend {p k : Nat} {r : Bool} {b : Box} {v : Profile}
    (hk : r = false → k = 0) (h : Inside b v) :
    Inside (extend p r b) (pushDepth p k v) := by
  by_cases z : p = 0
  · rw [show pushDepth p k v = v by funext q; simp [pushDepth,z]]
    simpa [extend,z] using h
  unfold extend
  rw [if_neg z]
  constructor
  · intro q
    simp only [Nat.testBit_or,Nat.testBit_two_pow,h.1,pushDepth]
    by_cases e : p = q
    · subst q
      simp [z]
    · simp [e]
  · simp only
    split
    · intro a ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      obtain ⟨pos,lo,eq⟩ := h.2 u hu
      split
      · next e =>
        subst p
        simp only [pushDepth,z,ne_eq,not_false_eq_true,and_self,ite_true,Bool.or_eq_false_iff]
        refine ⟨by omega,by omega,fun ⟨e₁,e₂⟩ => ?_⟩
        rw [hk e₁,eq e₂]
        omega
      · next e =>
        simp [pushDepth,Ne.symm e,pos,lo]; exact eq
    · next miss =>
      have zero : v p = 0 := by simpa [h.1] using miss
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · simp [pushDepth,z,zero]
        omega
      · obtain ⟨pos,lo,eq⟩ := h.2 a ha
        by_cases e : p = a.p
        · subst p
          omega
        · simp [pushDepth,e,pos,lo]; exact eq

theorem apart_sound {b c : Box} (h : apartBox b c = true) : Disj b c := by
  intro v hb hc
  obtain ⟨a,ha,h⟩ := List.any_eq_true.mp h
  obtain ⟨d,hd,h⟩ := List.any_eq_true.mp h
  obtain ⟨_,la,ea⟩ := hb.2 a ha
  obtain ⟨_,ld,ed⟩ := hc.2 d hd
  simp at h
  rw [h.1] at la ea
  rcases h.2 with ⟨r,t⟩ | ⟨r,t⟩
  · have := ea r
    omega
  · have := ed r
    omega

theorem audit_sound (bs : List Box) (t : Buckets) (ok : audit bs t = true) :
    bs.Pairwise Disj ∧ ∀ b ∈ bs, ∀ c ∈ t.getD b.bits [], Disj b c := by
  induction bs generalizing t with
  | nil => simp
  | cons b bs ih =>
    simp only [audit] at ok
    split at ok
    · next h =>
      obtain ⟨pair,prev⟩ := ih _ ok
      simp only [Std.HashMap.getD_insert,beq_iff_eq] at prev
      constructor
      · apply List.pairwise_cons.mpr
        refine ⟨?_,pair⟩
        intro c hc v hb hd
        have same : b.bits = c.bits := Nat.eq_of_testBit_eq
          (fun q => (hb.1 q).trans (hd.1 q).symm)
        apply prev c hc b _ v hd hb
        simp [same]
      · intro c hc d hd
        rcases List.mem_cons.mp hc with rfl|hc
        · exact apart_sound (List.all_eq_true.mp h _ hd)
        apply prev c hc d
        split
        · next e => exact List.mem_cons_of_mem _ (by rw [e]; exact hd)
        · exact hd
    · contradiction

end Cover48.Body