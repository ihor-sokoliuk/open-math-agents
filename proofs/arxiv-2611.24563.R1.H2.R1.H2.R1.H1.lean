import OMAReductions.R_arxiv_2611_24563_R1_H2_R1_H2_R1

-- Credit: @ihor-sokoliuk

open Polynomial OMA.R_arxiv_2611_24563_R1_H2_R1_H2_R1

/-- Each strict sign change contributes a distinct real root. -/
theorem OMA.solution : OMA.R_arxiv_2611_24563_R1_H2_R1_H2_R1.H1 := by
  intro P m hdeg l r hlr hord hneg
  let A := P.map (algebraMap ℚ ℝ)
  change A.Splits
  by_cases hA : A = 0
  · rw [hA]
    exact Polynomial.Splits.zero
  have root : ∀ i, ∃ x : ℝ, x ∈ Set.Ioo (l i : ℝ) (r i : ℝ) ∧ A.eval x = 0 := by
    intro i
    have h : A.eval (l i : ℝ) * A.eval (r i : ℝ) < 0 := by
      dsimp [A]
      rw [real_eval, real_eval]
      exact_mod_cast hneg i
    have le : (l i : ℝ) ≤ (r i : ℝ) := by exact_mod_cast (hlr i).le
    rcases mul_neg_iff.mp h with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact intermediate_value_Ioo' le A.continuous.continuousOn ⟨hn, hp⟩
    · exact intermediate_value_Ioo le A.continuous.continuousOn ⟨hn, hp⟩
  choose x hx he using root
  have mono : StrictMono x := by
    intro i j hij
    have le : (r i : ℝ) ≤ (l j : ℝ) := by exact_mod_cast hord i j hij
    exact ((hx i).2.trans_le le).trans (hx j).1
  have sub : Finset.univ.image x ⊆ A.roots.toFinset := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hA).mpr (he i))
  have bound : m ≤ A.roots.card := by
    have le := (Finset.card_le_card sub).trans (Multiset.toFinset_card_le _)
    simpa [Finset.card_image_of_injective _ mono.injective] using le
  apply splits_iff_card_roots.mpr
  refine le_antisymm (card_roots' A) (le_trans ?_ bound)
  rw [natDegree_map]
  exact hdeg
