import OMAReductions.R_arxiv_2008_00573_R1_H2_R1_H1_R2

-- Credit: @ihor-sokoliuk
/-!
# Twisting a loop across a bypassable dual edge

Use the one-edge twist from the parent
https://github.com/lefttosolve2/open-math-agents/pull/222505
on the dual and interchange the two orbit equivalences on returning.
-/

open OMA.S_arxiv_2008_00573 OMA.R_arxiv_2008_00573_R1_H2_R1_H1_R2

theorem OMA.R_arxiv_2008_00573_R1_H2_R1_H1_R2.dual_twist : OMA.R_arxiv_2008_00573_R1_H2_R1_H1_R2.H1 := by
  intro e M x loop orient bypass
  obtain ⟨D,dm,dv,df,_,do'⟩ := dual M
  have d0 : D.move 0 = M.move 2 := dm 0
  have d2 : D.move 2 = M.move 0 := dm 2
  have face : SameOrbit D.move {0, 1} x (D.move 2 x) := by
    rw [d2,df]
    exact loop
  have path : Relation.ReflTransGen (fun a b => ∃ i, D.move i a = b ∧
      ¬ (i = 0 ∧ (a = x ∨ a = D.move 0 x ∨ a = D.move 2 x ∨ a = D.move 0 (D.move 2 x))))
      x (D.move 0 x) := by
    rw [d0,d2]
    refine OMA.R_arxiv_2008_00573_R1_H2_R1.rtg_lift ?_ bypass
    rintro a b ⟨i,eq,ok⟩
    refine .single ⟨Equiv.swap 0 2 i,?_,?_⟩
    · rw [dm]
      simpa using eq
    rintro ⟨hi,h⟩
    exact ok ⟨(show ∀ i : Fin 3, Equiv.swap 0 2 i = 0 → i = 2 by decide) i hi,h⟩
  obtain ⟨N,nv,nf,no⟩ := OMA.R_arxiv_2008_00573_R1_H2_R1.twist D x face (do'.mpr orient) path
  obtain ⟨P,_,pv,pf,_,po⟩ := dual N
  refine ⟨P,fun a b => (pv a b).trans ((nf a b).trans (df a b)),?_,fun h => no (po.mp h)⟩
  intro a b
  exact (pf a b).trans ((nv a b).trans (dv a b))

/-- All even face degrees rule out dual bridges, so a single primal
loop suffices. No Euler bound or condition on the other edges is needed. -/
theorem OMA.R_arxiv_2008_00573_R1_H2_R1_H1_R2.even_faces
    {e n m : ℕ} (M : FlagMap e) {d : Fin n → ℕ} {t : Fin m → ℕ}
    (deg : HasDegrees M d t) (ori : IsOrientable M) (even : ∀ j, Even (t j))
    (loop : ∃ x, SameOrbit M.move {1, 2} x (M.move 0 x)) :
    ∃ N : FlagMap e, HasDegrees N d t ∧ ¬ IsOrientable N := by
  obtain ⟨x,hx⟩ := loop
  have path : Relation.ReflTransGen (fun a b => ∃ i, M.move i a = b ∧
        ¬ (i = 2 ∧ (a = x ∨ a = M.move 2 x ∨ a = M.move 0 x ∨ a = M.move 2 (M.move 0 x))))
        x (M.move 2 x) := by
    by_contra cut
    obtain ⟨U,odd⟩ := odd_cut M x deg ori cut
    exact (Nat.not_even_iff_odd.mpr odd) (Finset.even_sum t fun j _ => even j)
  obtain ⟨N,nv,nf,no⟩ := dual_twist e M x hx ori path
  obtain ⟨v,f,hv,hf,cv,cf⟩ := deg
  exact ⟨N,⟨v,f,fun a b => (hv a b).trans (nv a b).symm,
    fun a b => (hf a b).trans (nf a b).symm,cv,cf⟩,no⟩

theorem OMA.solution : OMA.R_arxiv_2008_00573_R1_H2_R1_H1_R2.H1 := dual_twist
