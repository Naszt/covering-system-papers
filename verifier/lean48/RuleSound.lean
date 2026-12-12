import Rules48
namespace Cover48.Cert
open Body Replay

theorem rule_sound {a : Tags} {c : Clause} {t : Tape}
    (root : Gate t rootId []) (h : rule a c = true) : Sat a t c := by
  cases c with
  | nil => contradiction
  | cons v vs =>
    rw [rule] at h
    rw [cons,Holds]
    split at h
    · next pos =>
      rw [if_pos pos]
      cases ht : tag a v with
      | one => exact .inl trivial
      | gate i s =>
        simp [ht] at h
        obtain ⟨rfl,rfl⟩ := h
        exact .inl root
      | cut => simp [ht] at h
      | exit p j d =>
        simp only [ht,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
        have lt := t.small p j h.1
        obtain ⟨w,mem,hw⟩ := List.any_eq_true.mp (h.2 (t.digit p j) (List.mem_range.mpr (by omega)))
        simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
        rcases List.mem_cons.mp mem with rfl|m
        · rw [← ht,hw.2]; exact .inl rfl
        · exact .inr ⟨w,m,by rw [Holds,if_pos hw.1,hw.2]; exact rfl⟩
    · next neg =>
      rw [if_neg neg]
      apply Classical.or_iff_not_imp_left.mpr
      intro nn
      have hv := Classical.byContradiction nn
      cases ht : tag a v with
      | one => simp [ht] at h
      | exit => simp [ht] at h
      | gate i s =>
        rw [ht] at h hv
        exact gate_ok hv h
      | cut p j k =>
        rw [ht] at h hv
        obtain ⟨w,mem,hw⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
        refine ⟨w,mem,?_⟩
        rw [Holds,if_pos hw.1,hw.2,Meaning]
        rw [Meaning] at hv
        omega

end Cover48.Cert