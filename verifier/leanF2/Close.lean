import Bridge
open Finset
namespace BinaryCover
noncomputable section
open scoped Classical
-- Past this prefix only the first non-continuation digit matters.
def cut (i : I) : ℕ := if i.val < 2 then 8 else if i.val < 3 then 4 else if i.val < 5 then 3 else 0
def Profile (x : Word) := Valid x ∧ ∀ i, x i (cut i) + 1 < 2 ^ wt i
def Small (d : Depth) := (∀ i, d i ≤ cut i + 1) ∧ (d 125 = 0 ∨ d 126 = 0)
def Body := ∃ B : Word → Depth → Prop,
    (∀ x, Profile x → ∃ d, B x d) ∧
    (∀ x d, B x d → Small d ∧ 8 ≤ weight d) ∧
    ∀ x y d, B x d → B y d → Agree x y d

-- Choose the closing depth by coding the initial digits. This may use more
-- depths than the economical per-ray assignment, but only finitely many.
abbrev Stamp := (i : I) → Fin 9 → Fin (2 ^ wt i)
def stamp (x : Word) (v : Valid x) : Stamp := fun i k => ⟨x i k.val, v i k.val⟩
private theorem coded : ∃ n : ℕ, Nonempty (Stamp ≃ Fin n) :=
  ⟨_, ⟨Fintype.equivFin Stamp⟩⟩
def key : Stamp ≃ Fin coded.choose := Classical.choice coded.choose_spec
def level (x : Word) (v : Valid x) := 10 + (key (stamp x v)).val
def N := 10 + coded.choose

theorem bounds {x : Word} (v : Valid x) : 10 ≤ level x v ∧ level x v < N := by
  unfold level N
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Fin.isLt _) _⟩

def closed (x : Word) (v : Valid x) (i : I) : Depth :=
  fun j => if j = i then level x v else if j = 125 ∨ j = 126 then 1 else 0
def Bad (x : Word) (i : I) :=
  ∀ k, cut i ≤ k → k < N → x i k + 1 = 2 ^ wt i

theorem cut_le (i : I) : cut i ≤ 9 := by unfold cut; split_ifs <;> decide

theorem close_agree {x y : Word} {vx : Valid x} {vy : Valid y} {i j : I}
    (hx : Bad x i) (hy : Bad y j) (he : closed x vx i = closed y vy j) :
    Agree x y (closed x vx i) := by
  have hi := congrFun he i
  have bx := bounds vx
  have by' := bounds vy
  unfold closed at hi
  rw [if_pos rfl] at hi
  by_cases e : i = j
  · subst j
    rw [if_pos rfl] at hi
    have hs : stamp x vx = stamp y vy :=
      key.injective (Fin.ext (Nat.add_left_cancel hi))
    intro p k hk
    by_cases lt : k < 9
    · exact congrArg Fin.val (congrFun (congrFun hs p) ⟨k,lt⟩)
    unfold closed at hk
    split at hk
    · subst p
      have c := cut_le i
      exact Nat.add_right_cancel ((hx k (by omega) (by omega)).trans
        (hy k (by omega) (by omega)).symm)
    · split at hk <;> omega
  · rw [if_neg e] at hi
    split at hi <;> omega

def Good (x : Word) := ∀ i, ¬ Bad x i
theorem exits {x : Word} (g : Good x) (i : I) :
    ∃ k, cut i ≤ k ∧ k < N ∧ x i k + 1 ≠ 2 ^ wt i := by
  by_contra h
  exact g i fun k hk hn => Classical.byContradiction fun hn' => h ⟨k,hk,hn,hn'⟩

def stop {x : Word} (g : Good x) (i : I) := Nat.find (exits g i)
theorem stop_spec {x : Word} (g : Good x) (i : I) :
    cut i ≤ stop g i ∧ stop g i < N ∧ x i (stop g i) + 1 ≠ 2 ^ wt i :=
  Nat.find_spec (exits g i)

def short {x : Word} (g : Good x) : Word :=
  fun i k => if k = cut i then x i (stop g i) else x i k

theorem short_ok {x : Word} (v : Valid x) (g : Good x) : Profile (short g) := by
  refine ⟨fun i k => ?_, fun i => ?_⟩
  · unfold short
    split <;> apply v
  · simp only [short, if_true]
    exact lt_of_le_of_ne (v i _) (stop_spec g i).2.2

def liftD {x : Word} (g : Good x) (d : Depth) : Depth :=
  fun i => if d i ≤ cut i then d i else stop g i + 1

theorem lifting {x : Word} (g : Good x) {d : Depth} (s : Small d) (i : I) :
    d i = min (liftD g d i) (cut i + 1) ∧ liftD g d i ≤ N := by
  have a := s.1 i
  have b := stop_spec g i
  unfold liftD
  split <;> omega

theorem lift_agree {x y : Word} {gx : Good x} {gy : Good y} {d : Depth}
    (he : liftD gx d = liftD gy d) (ha : Agree (short gx) (short gy) d) :
    Agree x y (liftD gx d) := by
  intro i k hk
  have ee := congrFun he i
  unfold liftD at ee hk
  by_cases lt : k < cut i
  · have a := ha i k (by split at hk <;> omega)
    simpa [short, lt.ne] using a
  have hd : ¬ d i ≤ cut i := by intro h; rw [if_pos h] at hk; omega
  rw [if_neg hd] at hk
  simp only [if_neg hd, Nat.succ.injEq] at ee
  by_cases last : k = stop gx i
  · have h := ha i (cut i) (by omega)
    simp only [short, if_true] at h
    rw [last, h, ee]
  have early {z : Word} (gz : Good z) (l : k < stop gz i) : z i k + 1 = 2 ^ wt i := by
    by_contra h
    exact Nat.find_min (exits gz i) l ⟨by omega, lt_trans l (stop_spec gz i).2.1, h⟩
  exact Nat.add_right_cancel ((early gx (by omega)).trans (early gy (by omega)).symm)

end
end BinaryCover
