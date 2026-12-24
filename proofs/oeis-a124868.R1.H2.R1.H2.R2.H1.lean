import OMAReductions.R_oeis_a124868_R1_H2_R1_H2_R2

-- Credit: @ihor-sokoliuk

/-! Distinct least obstructions give disjoint sets covering every rejected index. -/

theorem OMA.solution : OMA.R_oeis_a124868_R1_H2_R1_H2_R2.H1 := by
  classical
  intro M P bad dec
  let good := fun i => ∀ p ∈ P, ¬ bad p i
  let first := fun p => (Finset.range M).filter fun i =>
    bad p i ∧ ∀ q ∈ P, q < p → ¬ bad q i
  have disj : (P : Set ℕ).PairwiseDisjoint first := by
    intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨_, hpi, hps⟩ := Finset.mem_filter.mp hi
    obtain ⟨_, hqi, hqs⟩ := Finset.mem_filter.mp hj
    rcases lt_or_gt_of_ne hne with h | h
    · exact hqs p hp h hpi
    · exact hps q hq h hqi
  have cover : (Finset.range M).filter (fun i => ¬ good i) = P.biUnion first := by
    ext i
    constructor
    · intro hi
      obtain ⟨hm, hb⟩ := Finset.mem_filter.mp hi
      have hn : (P.filter (fun p => bad p i)).Nonempty := by
        by_contra h
        exact hb fun p hp hpi => h ⟨p, Finset.mem_filter.mpr ⟨hp, hpi⟩⟩
      obtain ⟨p, hp, least⟩ := Finset.exists_min_image _ id hn
      obtain ⟨hpp, hpi⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_biUnion.mpr ⟨p, hpp, Finset.mem_filter.mpr ⟨hm, hpi,
        fun q hq hlt hqi => (not_le_of_gt hlt) (least q (Finset.mem_filter.mpr ⟨hq, hqi⟩))⟩⟩
    · intro hi
      obtain ⟨p, hp, hpi⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨hm, hb, _⟩ := Finset.mem_filter.mp hpi
      exact Finset.mem_filter.mpr ⟨hm, fun hg => hg p hp hb⟩
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range M) good
  rw [cover, Finset.card_biUnion disj, Finset.card_range] at h
  exact h
