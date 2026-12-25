import OMAReductions.R_Green31_green_31_variants_abelian_R2_H2_R3
import Mathlib

/-!
# Fixed-size alteration for forbidden triples and quadruples
-/
-- Credit: @ihor-sokoliuk

open Finset

theorem OMA.solution : OMA.R_Green31_green_31_variants_abelian_R2_H2_R3.H2 := by
  intro G _ P E k m spec _hk budget
  let V := P.powersetCard k
  let hits := fun (j : ℕ) (U : Finset G) => ((E j).filter (· ⊆ U)).card
  have incidence (j : ℕ) (hj : j = 3 ∨ j = 4) :
      (∑ U ∈ V, hits j U) =
      (E j).card * (if j ≤ k then (P.card - j).choose (k - j) else 0) := by
    have count (T : Finset G) (ht : T ∈ E j) :
        (V.filter (T ⊆ ·)).card = if j ≤ k then (P.card - j).choose (k - j) else 0 := by
      obtain ⟨sub, size⟩ := spec j hj T ht
      by_cases h : j ≤ k
      · rw [if_pos h]
        unfold V
        rw [card_filter_powersetCard_subset T P k sub (size.trans_le h), size]
      · rw [if_neg h, card_eq_zero]
        apply eq_empty_iff_forall_notMem.mpr
        intro U hu
        obtain ⟨mem, tu⟩ := mem_filter.mp hu
        obtain ⟨_, uk⟩ := mem_powersetCard.mp mem
        exact h (size.symm.trans_le ((card_le_card tu).trans_eq uk))
    calc
      _ = ∑ U ∈ V, ∑ T ∈ E j, (if T ⊆ U then 1 else 0 : ℕ) := by simp [hits]
      _ = ∑ T ∈ E j, ∑ U ∈ V, (if T ⊆ U then 1 else 0 : ℕ) := sum_comm
      _ = ∑ _T ∈ E j, (if j ≤ k then (P.card - j).choose (k - j) else 0) := by
        refine sum_congr rfl ?_
        intro T ht
        simpa using count T ht
      _ = _ := by simp
  rw [← incidence 3 (.inl rfl), ← incidence 4 (.inr rfl)] at budget
  have good : ∃ U ∈ V, hits 3 U + hits 4 U + m ≤ k := by
    by_contra! h
    have lower : (∑ _U ∈ V, (k + 1)) ≤ ∑ U ∈ V, (hits 3 U + hits 4 U + m) :=
      sum_le_sum fun U hU => h U hU
    rw [sum_const, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
      smul_eq_mul, show V.card = P.card.choose k from card_powersetCard _ _,
      mul_comm _ (k + 1), mul_comm _ m] at lower
    exact budget.not_ge lower
  obtain ⟨U, hu, small⟩ := good
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hu
  let F := (E 3 ∪ E 4).filter (· ⊆ U)
  have inside (T : Finset G) (ht : T ∈ F) : T.Nonempty := by
    apply card_pos.mp
    rcases mem_union.mp (mem_filter.mp ht).1 with h | h
    · rw [(spec 3 (.inl rfl) T h).2]; decide
    · rw [(spec 4 (.inr rfl) T h).2]; decide
  let f := fun T : ↥F => (inside T.val T.property).choose
  let R := F.attach.image f
  have loss : R.card ≤ hits 3 U + hits 4 U := by
    calc
      R.card ≤ F.attach.card := card_image_le
      _ = F.card := card_attach
      _ ≤ _ := by
        unfold F hits
        rw [filter_union]
        exact card_union_le _ _
  refine ⟨U \ R, sdiff_subset.trans sub, ?_, ?_⟩
  · have bound := le_card_sdiff R U
    omega
  · intro j hj T ht contain
    have tf : T ∈ F := by
      refine mem_filter.mpr ⟨mem_union.mpr ?_, contain.trans sdiff_subset⟩
      rcases hj with rfl | rfl
      · exact .inl ht
      · exact .inr ht
    have hit : f ⟨T, tf⟩ ∈ T := (inside T tf).choose_spec
    have del : f ⟨T, tf⟩ ∈ R := mem_image_of_mem f (mem_attach F _)
    exact (mem_sdiff.mp (contain hit)).2 del

