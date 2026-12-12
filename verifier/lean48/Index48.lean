import Profile
namespace Cover48.Body
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def tab (n : Nat) := tabulate nodes (limits nodes) n
def fam (i : Nat) := (tab 18849)[i]?.getD empty

theorem tab_succ (n : Nat) : tab (n+1) =
    (tab n).push (buildAt nodes (limits nodes) n (fun c => (tab n)[c]?.getD empty)) := by
  unfold tab tabulate
  rw [Nat.fold_succ]

theorem tab_size (n : Nat) : (tab n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tab_succ, Array.size_push,ih]

theorem stable {i m n : Nat} (hi : i < m) (hm : m ≤ n) :
    (tab n)[i]? = (tab m)[i]? := by
  induction n with
  | zero => have : m = 0 := by omega
            rw [this]
  | succ n ih =>
    by_cases e : m = n+1
    · rw [e]
    · rw [tab_succ, Array.getElem?_push,tab_size,if_neg (by omega),ih (by omega)]

theorem fam_eq {i : Nat} (hi : i < 18849) :
    fam i = buildAt nodes (limits nodes) i fam := by
  unfold fam
  rw [stable (Nat.lt_succ_self i) hi,tab_succ,Array.getElem?_push,tab_size,if_pos rfl]
  simp only [Option.getD_some,buildAt]
  have eq : (fun c => if c < i then (tab i)[c]?.getD empty else empty) =
      (fun c => if c < i then (tab 18849)[c]?.getD empty else empty) := by
    funext c
    split
    · next h => rw [stable h (Nat.le_of_lt hi)]
    · rfl
  rw [eq]

theorem root_fam : mainFamily = fam rootId := by
  unfold mainFamily compile
  rw [layout.1]
  rfl

def offset (f : Nat → Family) (c : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (_,a)::es => if a = c then 0 else (f a).size + offset f c es

def emitWord (p d k : Nat) (ws : List Word) :=
  if p = 0 then ws else insertDigit p d k ws

theorem join_cases (a b : Family) (r k : Nat) (hr : r < (join a b).size) :
    (r < a.size ∧ (join a b).pick r k = a.pick r k) ∨
    (∃ s, s < b.size ∧ r = a.size+s ∧ (join a b).pick r k = b.pick s k) := by
  unfold join at *
  by_cases ha : (a.size == 0) = true
  · simp only [if_pos ha] at hr ⊢
    have hz : a.size = 0 := by simpa using ha
    exact .inr ⟨r,hr,by omega,rfl⟩
  · simp only [if_neg ha] at hr ⊢
    by_cases hb : (b.size == 0) = true
    · simp only [if_pos hb] at hr ⊢
      exact .inl ⟨hr,trivial⟩
    · simp only [if_neg hb] at hr ⊢
      change r < a.size+b.size at hr
      by_cases h : r < a.size
      · exact .inl ⟨h,if_pos h⟩
      · exact .inr ⟨r-a.size,by omega,by omega,if_neg h⟩

theorem fork_cases (f : Nat → Family) (p k : Nat) (hp : p = 0 ∨ p ∈ alphabet)
    (hk : p = 0 → k = 0) (es : List (Nat × Nat)) (nd : (es.map Prod.snd).Nodup)
    (r : Nat) (hr : r < (forks p f es).size) :
    ∃ d c j, (d,c) ∈ es ∧ j < (f c).size ∧ r = offset f c es + j ∧
      (forks p f es).pick r k = emitWord p d k ((f c).pick j 0) := by
  induction es generalizing r with
  | nil => exact False.elim (Nat.not_lt_zero _ hr)
  | cons a es ih =>
    obtain ⟨d,c⟩ := a
    let head := if p == 0 then f c else digit p d (f c)
    have sz : head.size = (f c).size := by
      rcases hp with h|h
      · simp [head,h]
      · simp [head,digit,h]; split <;> rfl
    have pk : head.pick r k = emitWord p d k ((f c).pick r 0) := by
      by_cases h : p = 0
      · simp [head,h,hk h,emitWord]
      · simp [head,h,digit,hp.resolve_left h,emitWord]
    change r < (join head (forks p f es)).size at hr
    rcases join_cases _ _ _ k hr with ⟨lt,e⟩ | ⟨s,lt,rs,e⟩
    · exact ⟨d,c,r,by simp,sz ▸ lt,by simp [offset],e.trans pk⟩
    · obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
      obtain ⟨d',c',j,m,l,u,v⟩ := ih tail s lt
      have ne : c ≠ c' := by
        intro eq
        apply no
        change c ∈ es.map Prod.snd
        rw [eq]
        exact List.mem_map_of_mem (f := Prod.snd) m
      refine ⟨d',c',j,List.mem_cons_of_mem _ m,l,?_,e.trans v⟩
      rw [offset,if_neg ne,rs,sz,u,Nat.add_assoc]

def below (i c : Nat) := if c < i then fam c else empty
def groupAt (i : Nat) := forks (node i).p (below i) (node i).edges.toList
def rankAt (i c k j : Nat) :=
  (groupAt i).size*k + (offset (below i) c (node i).edges.toList + j)

theorem branch {i r : Nat} (hi : i < 18849) (hn : 2 ≤ i) (hr : r < (fam i).size) :
    ∃ c k j d, c ∈ kids i ∧ ((node i).arrow = false → k = 0) ∧
      j < (fam c).size ∧ r = rankAt i c k j ∧
      (fam i).pick r 0 = emitWord (node i).p d k ((fam c).pick j 0) := by
  obtain ⟨nd,hp,ha,ch⟩ := facts hi
  have eq : fam i = if (node i).arrow then
      layers ((limits nodes)[(node i).p]?.getD 0) (groupAt i) else groupAt i := by
    rw [fam_eq hi,buildAt,if_neg (by omega)]
    rfl
  have parts : ∃ s k, s < (groupAt i).size ∧ ((node i).arrow = false → k = 0) ∧
      r = (groupAt i).size*k + s ∧ (fam i).pick r 0 = (groupAt i).pick s k := by
    rw [eq] at hr ⊢
    by_cases h : (node i).arrow = true
    · simp only [if_pos h] at hr ⊢
      have pos : 0 < (groupAt i).size := by
        by_cases e : (groupAt i).size = 0
        · simp [layers,e] at hr
        · omega
      exact ⟨_,_,Nat.mod_lt r pos,by simp [h],(Nat.div_add_mod _ _).symm,rfl⟩
    · simp only [if_neg h] at hr ⊢
      exact ⟨r,0,hr,by simp,by simp,rfl⟩
  obtain ⟨s,k,lt,hk,rs,pick⟩ := parts
  have zero : (node i).p = 0 → k = 0 := by
    intro e
    apply hk
    cases h : (node i).arrow with
    | true => exact False.elim (ha h e)
    | false => rfl
  obtain ⟨d,c,j,m,l,t,u⟩ := fork_cases (below i) (node i).p k
    (hp.imp_right And.left) zero _ nd s lt
  have hc : c ∈ kids i := List.mem_map_of_mem (f := Prod.snd) m
  have child : below i c = fam c := if_pos (ch c hc).1
  rw [child] at l u
  exact ⟨c,k,j,d,hc,hk,l,rs.trans (congrArg _ t),pick.trans u⟩

#print axioms branch
end Cover48.Body