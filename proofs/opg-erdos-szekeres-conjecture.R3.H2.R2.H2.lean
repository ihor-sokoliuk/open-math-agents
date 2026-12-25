import OMAReductions.R_opg_erdos_szekeres_conjecture_R3_H2_R2

/-!
# From a maximal disjoint family to a bounded transversal

Credit: @ihor-sokoliuk
-/

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_opg_erdos_szekeres_conjecture_R3_H2_R2.H2 := by
  intro α inst F r h
  let A := F.powerset.filter fun P : Finset (Finset α) => (↑P : Set (Finset α)).PairwiseDisjoint id
  have ha : A.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by
    intro x hx; simp at hx⟩⟩
  obtain ⟨P,hp,hmax⟩ := exists_max_image A card ha
  obtain ⟨hs,hd⟩ := mem_filter.mp hp
  have hs' := mem_powerset.mp hs
  refine ⟨P,hs',hd,?_,?_⟩
  · rw [mul_comm]
    exact card_biUnion_le_card_mul P id r (fun U hu => (h U (hs' hu)).2)
  intro U hu hdis
  have hn : U ∉ P := by
    intro hU
    obtain ⟨x,hx⟩ := (h U hu).1
    exact disjoint_left.mp hdis hx (mem_biUnion.mpr ⟨U,hU,hx⟩)
  have hnew : insert U P ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hu hs'),?_⟩
    rw [coe_insert]
    refine hd.insert fun V hv _ => disjoint_left.mpr ?_
    exact fun x hx hxV => disjoint_left.mp hdis hx (mem_biUnion.mpr ⟨V,hv,hxV⟩)
  simpa [card_insert_of_notMem hn] using hmax _ hnew

