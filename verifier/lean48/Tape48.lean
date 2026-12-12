import Follow48
namespace Cover48.Body

theorem split_run {p : Nat} (hp : 1 < p) (x : Nat) :
    ∃ k d y : Nat, d+1 < p ∧ x+1 = p^k * (d+1+p*y) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have lt := Nat.mod_lt x (show 0 < p by omega)
    have e := Nat.mod_add_div x p
    by_cases h : x%p+1 < p
    · exact ⟨0,x%p,x/p,h,by rw [Nat.pow_zero,Nat.one_mul]; omega⟩
    · have pos : 0 < x := by
        by_cases hz : x = 0
        · subst x
          simp at h
          omega
        · omega
      obtain ⟨k,d,y,hd,he⟩ := ih (x/p) (Nat.div_lt_self pos hp)
      refine ⟨k+1,d,y,hd,?_⟩
      rw [Nat.pow_succ',Nat.mul_assoc,← he,Nat.mul_add,Nat.mul_one]
      omega

structure Tape where
  len : Nat → Nat → Nat
  digit : Nat → Nat → Nat
  val : Nat → Nat → Int
  small : ∀ p j, 1 < p → digit p j + 1 < p
  law : ∀ p j, 1 < p → val p j + 1 =
    (p:Int)^(len p j) * ((digit p j:Int)+1+p*val p (j+1))

structure Run (p x : Nat) where
  k : Nat
  d : Nat
  y : Nat
  ok : 1 < p → d+1 < p ∧ x+1 = p^k * (d+1+p*y)

noncomputable def block (p x : Nat) : Run p x := Classical.choice (by
  by_cases h : 1 < p
  · obtain ⟨k,d,y,ok⟩ := split_run h x
    exact ⟨⟨k,d,y,fun _ => ok⟩⟩
  · exact ⟨⟨0,0,0,fun t => False.elim (h t)⟩⟩)

noncomputable def tail (x p : Nat) : Nat → Nat
  | 0 => x
  | j+1 => (block p (tail x p j)).y

noncomputable def tape (x : Nat) : Tape where
  len p j := (block p (tail x p j)).k
  digit p j := (block p (tail x p j)).d
  val p j := tail x p j
  small p j h := ((block p (tail x p j)).ok h).1
  law p j h := by
    have e := congrArg Int.ofNat ((block p (tail x p j)).ok h).2
    change ((↑(tail x p j + 1) : Int)) = _ at e
    simp only [Int.natCast_add,Int.cast_ofNat_Int] at e
    exact e

abbrev Cursor := Nat × Nat

def Tape.agree (t : Tape) (p : Nat) (c : Cursor) (x : Int) : Prop :=
  c.2 ≤ t.len p c.1 ∧ x + 1 =
    (p:Int)^(t.len p c.1 - c.2) * ((t.digit p c.1:Int)+1+p*t.val p (c.1+1))

theorem Tape.start (t : Tape) {p : Nat} (hp : 1 < p) (j : Nat) :
    t.agree p (j,0) (t.val p j) := ⟨Nat.zero_le _,t.law p j hp⟩

def cursor (s : Replay.Pos) (p : Nat) : Cursor :=
  ((s.find? (·.1 == p)).getD (p,0,0)).2

def setPos (s : Replay.Pos) (p : Nat) (z : Cursor) : Replay.Pos :=
  (p,z)::s.filter (·.1 != p)

theorem cursor_set (s : Replay.Pos) (p : Nat) (z : Cursor) (q : Nat) :
    cursor (setPos s p z) q = if p = q then z else cursor s q := by
  by_cases e : p = q
  · simp [cursor,setPos,e]
  · have h : (s.filter (·.1 != p)).find? (·.1 == q) = s.find? (·.1 == q) := by
      induction s with
      | nil => rfl
      | cons a s ih =>
        by_cases t : a.1 = p
        · simp [t,e,ih]
        · simp [t,List.find?_cons,ih]
    simp [setPos,cursor,e,h]

def checkPos (i : Nat) (s t : Replay.Pos) : Bool :=
  (s ++ t).all (fun a => !(mask i).testBit a.1 || cursor s a.1 == cursor t a.1)

theorem cursor_off {s : Replay.Pos} {q : Nat} (none : ∀ a ∈ s, a.1 ≠ q) :
    cursor s q = (0,0) := by
  have e : s.find? (·.1 == q) = Option.none := List.find?_eq_none.mpr
    (fun a ha => by simp [none a ha])
  simp [cursor,e]

theorem checkPos_sound {i : Nat} {s t : Replay.Pos} (h : checkPos i s t = true)
    {p : Nat} (live : (mask i).testBit p = true) : cursor s p = cursor t p := by
  by_cases e : ∃ a ∈ s ++ t, a.1 = p
  · obtain ⟨a,ha,rfl⟩ := e
    simpa [live] using List.all_eq_true.mp h a ha
  · have off : ∀ a ∈ s ++ t, a.1 ≠ p := fun a ha eq => e ⟨a,ha,eq⟩
    rw [cursor_off (s := s) (q := p) (fun a ha => off a (by simp [ha])),
        cursor_off (s := t) (q := p) (fun a ha => off a (by simp [ha]))]

end Cover48.Body