import Low48
import Digits

namespace Cover48
open Body BodyEncoding

-- Defined independently of any coverage proof.
def system (t : Fin total) : Row :=
  if h : t.val < bodySize then row ⟨t,h⟩
  else extra (entry ⟨(t.val-bodySize)/491,by have := size_eq; omega⟩)
             ⟨(t.val-bodySize)%491,by omega⟩

theorem system_body (i : Fin bodySize) : system (front i) = row i := by
  simp [system,front,i.isLt]

theorem system_tail (i : Fin 145) (d : Fin 491) :
    system (back i d) = extra (entry i) d := by
  unfold system back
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

theorem system_lower (t : Fin total) : 48 ≤ (system t).m := by
  rcases cases_rows t with ⟨i,rfl⟩ | ⟨i,d,rfl⟩
  · rw [system_body]; exact lower i
  · rw [system_tail]; exact extra_lower i d

theorem system_witness :
    (system (front witness)).m = 48 ∧ (system (front witness)).a = 22 := by
  rw [system_body]; exact witness_row

theorem system_disjoint (i : Fin bodySize) (j : Fin 145) (d : Fin 491) :
    (system (front i)).m ≠ (system (back j d)).m := by
  rw [system_body,system_tail]
  intro h
  apply fresh i
  rw [h]
  exact Nat.dvd_mul_left _ _

theorem system_injective (s t : Fin total) (h : (system s).m = (system t).m) : s = t := by
  rcases cases_rows s with ⟨i,rfl⟩ | ⟨i,d,rfl⟩ <;>
    rcases cases_rows t with ⟨j,rfl⟩ | ⟨j,e,rfl⟩
  · rw [system_body,system_body] at h
    exact congrArg front (body_injective i j h)
  · exact False.elim (system_disjoint i j e h)
  · exact False.elim (system_disjoint j i d h.symm)
  · rw [system_tail,system_tail] at h
    obtain ⟨rfl,rfl⟩ := extra_unique i j d e h
    rfl

theorem unique_minimum (t : Fin total) (h : (system t).m = 48) :
    t = front witness ∧ (system t).a = 22 := by
  have e := system_injective t _ (h.trans system_witness.1.symm)
  exact ⟨e,by rw [e]; exact system_witness.2⟩

#print axioms system_injective
#print axioms unique_minimum
end Cover48