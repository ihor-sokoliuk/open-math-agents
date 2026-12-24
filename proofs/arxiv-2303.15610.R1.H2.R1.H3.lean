import OMAReductions.R_arxiv_2303_15610_R1_H2_R1

/-!
# Closing-edge obstruction

Separate the wraparound edge from the successive edges of a permutation.
We use adjacent_edges_no_interior_crossing by @dynamicwebpaige in
arxiv-2303.15610.R1 to exclude both endpoints from a blocking edge.
-/
-- Credit: @ihor-sokoliuk

open OMA.S_arxiv_2303_15610

theorem OMA.solution : OMA.R_arxiv_2303_15610_R1_H2_R1.H3 := by
  intro n hn D p e he hpath hbad
  have split (g : Edge n) (hg : g ∈ CycleEdges p) : g ∈ PathEdges p ∨ g = e := by
    obtain ⟨i, hi⟩ := hg
    by_cases h : i.val + 1 < n
    · left
      refine ⟨i.val, h, ?_⟩
      rw [hi]
      simp only [Nat.mod_eq_of_lt h]
    · right
      have hl : i = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
      have hz : (⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin n) =
          ⟨0, by omega⟩ := by
        apply Fin.ext
        simp only [show i.val + 1 = n by omega, Nat.mod_self]
      apply Subtype.ext
      rw [hi, he, hz, Sym2.eq_swap]
      exact congrArg (fun j => s(p ⟨0, by omega⟩, p j)) hl
  by_contra h
  apply hbad
  intro g hg f hf hgf t u ht hu heq
  have disj (a b : Edge n) (hab : a ≠ b) (v w : unitInterval)
      (hv : (v : ℝ) ∈ Set.Ioo 0 1) (heq' : D.edge a v = D.edge b w) :
      ∀ x ∈ a.val, x ∉ b.val := by
    intro x hx hy
    exact OMA.R_arxiv_2303_15610_R1.adjacent_edges_no_interior_crossing
      D hab hx hy v w hv heq'
  rcases split g hg with hgp | rfl <;> rcases split f hf with hfp | hfe
  · exact hpath g hgp f hfp hgf t u ht hu heq
  · subst f
    exact h ⟨g, hgp, hgf.symm, disj e g hgf.symm u t hu heq.symm, u, t, hu, ht, heq.symm⟩
  · exact h ⟨f, hfp, hgf, disj g f hgf t u ht heq, t, u, ht, hu, heq⟩
  · exact hgf hfe.symm

