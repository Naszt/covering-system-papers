import Body
namespace Cover48.Body
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def bez (m n : Nat) : Int × Int :=
  if _h : 0 < m then
    let z := bez (n%m) m
    (z.2 - z.1 * ↑(n/m),z.1)
  else (0,1)
termination_by m
decreasing_by exact Nat.mod_lt _ _h

theorem bezout (m n : Nat) :
    (bez m n).1 * m + (bez m n).2 * n = (Nat.gcd m n : Int) := by
  induction m,n using Nat.gcd.induction with
  | H0 n => simp [bez]
  | H1 m n hm ih =>
    rw [bez, dif_pos hm, Nat.gcd_rec m n, ← ih]
    simp only [Int.sub_mul,Int.mul_assoc]
    have e : (↑(n%m) : Int) = ↑n - ↑(n/m) * ↑m := by
      have t := Nat.mod_add_div n m
      rw [Nat.mul_comm] at t
      rw [← Int.natCast_mul]
      omega
    rw [e,Int.mul_sub]
    omega

def combine (m n : Nat) (a b : Int) :=
  a + (bez m n).1 * m * (b-a)

theorem combine_left (m n : Nat) (a b : Int) :
    combine m n a b % m = a % m := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.dvd_iff_emod_eq_zero]
  unfold combine
  rw [Int.add_comm a, Int.add_sub_cancel, Int.mul_comm _ (m:Int), Int.mul_assoc]
  exact Int.dvd_mul_right _ _

theorem combine_right {m n : Nat} (cop : Nat.Coprime m n) (a b : Int) :
    combine m n a b % n = b % n := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.dvd_iff_emod_eq_zero]
  have h := bezout m n
  rw [cop.gcd_eq_one] at h
  have t : (bez m n).1 * m = 1 - (n:Int) * (bez m n).2 := by
    rw [Int.mul_comm (n:Int)]
    omega
  refine ⟨(bez m n).2 * (a-b),?_⟩
  unfold combine
  rw [t,Int.sub_mul,Int.one_mul,Int.mul_assoc,
    Int.mul_sub (bez m n).2, Int.mul_sub (bez m n).2, Int.mul_sub (n:Int), Int.mul_sub (n:Int)]
  omega

def representative : List Word → Int
  | [] => 0
  | w::ws => combine w.m (volume ws) w.a (representative ws) % (↑(w.m * volume ws) : Int)

def Matches (ws : List Word) (x : Int) : Prop :=
  ∀ w ∈ ws, x % (w.m:Int) = (w.a:Int) % w.m

theorem cop_rest {ws : List Word} {q : Nat} (g : Good ws) (hq : q ∈ alphabet)
    (hn : ∀ u ∈ ws, u.p ≠ q) : Nat.Coprime (volume ws) q := by
  induction ws with
  | nil => exact Nat.coprime_one_left _
  | cons w ws ih =>
    obtain ⟨_,_,hc,_,_,gt⟩ := g
    simp only [List.forall_mem_cons] at hn
    exact (hc q hq (Ne.symm hn.1)).mul_left (ih gt hn.2)

theorem match_iff {ws : List Word} (g : Good ws) (x : Int) :
    x % (volume ws : Int) = representative ws % (volume ws : Int) ↔ Matches ws x := by
  induction ws with
  | nil => simp [volume,Matches]
  | cons w ws ih =>
    obtain ⟨hp,_,_,⟨k,hk⟩,hn,gt⟩ := g
    have cop : Nat.Coprime w.m (volume ws) := by
      rw [hk]
      exact (cop_rest gt hp hn).symm.pow_left _
    let y := combine w.m (volume ws) w.a (representative ws)
    have l : y % w.m = (w.a:Int) % w.m := combine_left _ _ _ _
    have r : y % (volume ws : Int) = representative ws % (volume ws : Int) :=
      combine_right cop _ _
    simp only [volume,representative,Int.emod_emod,Matches,List.forall_mem_cons]
    change x % (↑(w.m * volume ws) : Int) = y % (↑(w.m * volume ws) : Int) ↔
      x % (w.m:Int) = _ ∧ Matches ws x
    rw [← ih gt, ← l, ← r]
    simp only [Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.dvd_iff_emod_eq_zero,
      Int.ofNat_dvd_left]
    exact ⟨fun d => ⟨Nat.dvd_trans (Nat.dvd_mul_right _ _) d,
      Nat.dvd_trans (Nat.dvd_mul_left _ _) d⟩,fun h => cop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩

def row (i : Fin bodySize) : Row := ⟨volume (path i),representative (path i)⟩

theorem hit_iff (i : Fin bodySize) (x : Int) : Hit (row i) x ↔ Matches (path i) x :=
  match_iff (sound i).1 x

theorem lower (i : Fin bodySize) : 48 ≤ (row i).m := (sound i).2

theorem fresh (i : Fin bodySize) : ¬491 ∣ (row i).m := by
  intro h
  have he := (good_fresh (sound i).1).symm.eq_one_of_dvd h
  omega

theorem witness_row : (row witness).m = 48 ∧ (row witness).a = 22 := by native_decide

def Separated : Prop :=
  ∀ i j : Fin bodySize, volume (path i) = volume (path j) → i = j

def MissImpliesSat (f : Std.Sat.CNF Nat) : Prop :=
  ∀ x : Int, 0 ≤ x → (∀ i, ¬Matches (path i) x) →
    (∀ j, ¬Late (entry j) x) → ∃ a, f.eval a = true

def instanceOf {f : Std.Sat.CNF Nat} (s : Separated) (e : MissImpliesSat f) : BodyEncoding f where
  row := row
  lower := lower
  fresh := fresh
  witness := ⟨witness,witness_row⟩
  separate := s
  encode := fun x hx hm => e x hx (fun i h => hm i ((hit_iff i x).mpr h))

#print axioms instanceOf
#print axioms hit_iff
#print axioms witness_row
end Cover48.Body