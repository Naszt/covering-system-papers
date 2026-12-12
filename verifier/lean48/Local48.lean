import Index48
namespace Cover48.Body
set_option maxHeartbeats 4000000

def Represents (ws : List Word) (v : Profile) :=
  ∀ q ∈ alphabet, factor q ws = q ^ v q

theorem represents_emit {ws : List Word} {v : Profile} (h : Represents ws v)
    (p d k : Nat) : Represents (emitWord p d k ws) (pushDepth p k v) := by
  intro q hq
  by_cases hp : p = 0
  · simp [emitWord,pushDepth,hp,h q hq]
  · by_cases e : p = q
    · subst q
      simp [emitWord,hp,factor_insert,pushDepth,h p hq,Nat.pow_add]
    · simp [emitWord,pushDepth,hp,e,factor_insert,h q hq]

theorem realizable (i : Nat) (hi : i < 18849) (r : Nat) (hr : r < (fam i).size) :
    ∃ v, Walk i v ∧ Represents ((fam i).pick r 0) v := by
  induction i using Nat.strongRecOn generalizing r with
  | ind i ih =>
    by_cases small : i < 2
    · have eq := fam_eq hi
      rw [eq,buildAt,if_pos small] at hr ⊢
      split at hr
      · exact False.elim (Nat.not_lt_zero _ hr)
      · next h =>
        have e : i = 1 := by simp at h; omega
        subst i
        exact ⟨_,Walk.unit,fun q _ => by simp [unit,factor]⟩
    obtain ⟨c,k,j,d,hc,hk,hj,_,hp⟩ := branch hi (by omega) hr
    have lt := ((facts hi).2.2.2 c hc).1
    obtain ⟨v,w,h⟩ := ih c lt (by omega) j hj
    rw [hp]
    exact ⟨_,Walk.step hi hc hk w,represents_emit h _ _ _⟩

theorem zero_off {i : Nat} {v : Profile} (w : Walk i v) {q : Nat} (h : q ∉ alphabet) :
    v q = 0 := by
  induction w with
  | unit => rfl
  | @step i c k v hi hc hk child ih =>
    unfold pushDepth
    split
    · next e =>
      obtain ⟨nz,rfl⟩ := e
      exact False.elim (h (((facts hi).2.1.resolve_left nz).1))
    · exact ih

theorem same_profile {i : Nat} {xs ys : List Word} {v w : Profile}
    (a : Walk i v) (b : Walk i w) (hv : Represents xs v) (hw : Represents ys w)
    (eq : ∀ q ∈ alphabet, factor q xs = factor q ys) : v = w := by
  funext q
  by_cases h : q ∈ alphabet
  · have e := (hv q h).symm.trans ((eq q h).trans (hw q h))
    have pos := (axesOK q h).1
    rcases Nat.lt_trichotomy (v q) (w q) with lt|same|gt
    · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right pos lt)) e)
    · exact same
    · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right pos gt)) e.symm)
  · exact (zero_off a h).trans (zero_off b h).symm

-- Only distinct children remain. No finite indices or arrow ranks occur here.
def Siblings (i : Nat) : Prop :=
  ∀ c ∈ kids i, ∀ d ∈ kids i, ∀ v, Walk c v → Walk d v → c = d

inductive Clean : Nat → Prop where
  | mk {i : Nat} (sep : Siblings i) (below : ∀ c ∈ kids i, Clean c) : Clean i

theorem index_unique (i : Nat) (clean : Clean i) (hi : i < 18849)
    (r s : Nat) (hr : r < (fam i).size) (hs : s < (fam i).size)
    (eq : ∀ q ∈ alphabet, factor q ((fam i).pick r 0) = factor q ((fam i).pick s 0)) :
    r = s := by
  induction i using Nat.strongRecOn generalizing r s with
  | ind i ih =>
    by_cases small : i < 2
    · rw [fam_eq hi,buildAt,if_pos small] at hr hs
      by_cases z : i = 0 <;> simp [z,unit,empty] at hr hs <;> omega
    obtain ⟨c,k,j,d,hc,hk,hj,rr,pr⟩ := branch hi (by omega) hr
    obtain ⟨c',k',j',d',hc',hk',hj',rs,ps⟩ := branch hi (by omega) hs
    have ch := (facts hi).2.2.2
    have lc := (ch c hc).1
    have lc' := (ch c' hc').1
    obtain ⟨v,a,hv⟩ := realizable c (by omega) j hj
    obtain ⟨w,b,hw⟩ := realizable c' (by omega) j' hj'
    rw [pr,ps] at eq
    have e := same_profile (Walk.step hi hc hk a) (Walk.step hi hc' hk' b)
      (represents_emit hv _ d _) (represents_emit hw _ d' _) eq
    obtain ⟨rfl,rfl⟩ := peel hi hc hc' hk hk' a b e
    obtain ⟨sep,sub⟩ := clean
    have ec := sep c hc c' hc' _ a b
    subst c'
    have ej := ih c lc (sub c hc) (by omega) j j' hj hj' (fun q h => (hv q h).trans (hw q h).symm)
    rw [rr,rs,ej]

theorem depth_of_clean (sep : Clean rootId) : DepthSeparated := by
  intro i j ne
  apply Classical.byContradiction
  intro h
  apply ne
  apply Fin.ext
  have hi : rootId < 18849 := by rw [layout.2.1]; decide
  have sz := bounds.1
  rw [root_fam] at sz
  apply index_unique rootId sep hi i.val j.val (sz.symm ▸ i.isLt) (sz.symm ▸ j.isLt)
  intro q hq
  rw [← root_fam]
  exact Classical.byContradiction (fun neq => h ⟨q,hq,neq⟩)

#print axioms depth_of_clean
end Cover48.Body