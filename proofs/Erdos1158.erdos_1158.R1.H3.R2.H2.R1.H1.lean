import OMAReductions.R_Erdos1158_erdos_1158_R1_H3_R2_H2_R1

-- Credit: @ihor-sokoliuk

/-! The union of selected entries destroys every marked complete slice.
The cardinality of the union is the exact loss from the original set. -/

open Finset

theorem OMA.solution : OMA.R_Erdos1158_erdos_1158_R1_H3_R2_H2_R1.H1 := by
  intro I X Y _ _ _ _ F A D pick hD hpick U
  have sub : U ⊆ A := by
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp (hD i hy)).2 (hpick i y)
  refine ⟨sub, card_sdiff_add_card_eq_card sub,
    card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le), ?_⟩
  intro i
  have avoid : (univ.filter (fun y => F i y ⊆ A \ U)) ⊆
      (univ.filter (fun y => F i y ⊆ A)) \ D i := by
    intro y hy
    have full := (mem_filter.mp hy).2
    apply mem_sdiff.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _, full.trans sdiff_subset⟩, fun h => ?_⟩
    have hmem : pick i y ∈ U :=
      mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨y, h, rfl⟩⟩
    exact (mem_sdiff.mp (full (hpick i y))).2 hmem
  exact (card_le_card avoid).trans_eq (card_sdiff_of_subset (hD i))
