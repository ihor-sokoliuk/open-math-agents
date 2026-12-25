import OMAReductions.R_burdzy_twin_peaks_grid_R3_H1_R1_H4_R1

/-!
# Weighted inversion for marked subsets

Fixing a marked set T leaves every subset of P minus T free.
The alternating sum over these choices vanishes unless T is P.
-/
-- Credit: @ihor-sokoliuk

open Finset

theorem OMA.solution : OMA.R_burdzy_twin_peaks_grid_R3_H1_R1_H4_R1.H2 := by
  classical
  intro V P d w
  have cancel (T : Finset V) (ht : T ∈ P.powersetCard d) :
      (∑ S ∈ P.powerset with T ⊆ S, (-1:ℝ) ^ (S.card - d)) =
        if T = P then 1 else 0 := by
    obtain ⟨sub,card⟩ := mem_powersetCard.mp ht
    have reduce : (∑ U ∈ (P \ T).powerset, (-1:ℝ) ^ U.card) =
        ∑ S ∈ P.powerset with T ⊆ S, (-1:ℝ) ^ (S.card - d) := by
      refine sum_bij (fun U _ => U ∪ T) ?_ ?_ ?_ ?_
      · intro U hU
        exact mem_filter.mpr ⟨mem_powerset.mpr
          (union_subset ((mem_powerset.mp hU).trans sdiff_subset) sub), subset_union_right⟩
      · intro U hU W hW eq
        have dis (A : Finset V) (hA : A ∈ (P \ T).powerset) : Disjoint A T :=
          disjoint_of_subset_left (mem_powerset.mp hA) disjoint_sdiff_self_left
        simpa only [union_sdiff_cancel_right (dis U hU), union_sdiff_cancel_right (dis W hW)]
          using congrArg (fun A => A \ T) eq
      · intro S hS
        obtain ⟨hs,ts⟩ := mem_filter.mp hS
        refine ⟨S \ T, mem_powerset.mpr ?_, sdiff_union_of_subset ts⟩
        intro x hx
        exact mem_sdiff.mpr ⟨mem_powerset.mp hs (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
      · intro U hU
        have dis : Disjoint U T :=
          disjoint_of_subset_left (mem_powerset.mp hU) disjoint_sdiff_self_left
        rw [card_union_of_disjoint dis, card, Nat.add_sub_cancel]
    rw [← reduce]
    by_cases eq : T = P
    · subst T
      simp
    · rw [if_neg eq]
      have nonempty : (P \ T).Nonempty := by
        by_contra h
        have empty := not_nonempty_iff_eq_empty.mp h
        exact eq (Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp empty))
      exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty nonempty
  have expand (S : Finset V) (hs : S ∈ P.powerset) :
      (∑ T ∈ S.powersetCard d, w T) =
        ∑ T ∈ P.powersetCard d, if T ⊆ S then w T else 0 := by
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext T
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.1.trans (mem_powerset.mp hs), h.2⟩, h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩
  calc
    _ = ∑ S ∈ P.powerset, ∑ T ∈ P.powersetCard d,
          (if T ⊆ S then (-1:ℝ) ^ (S.card - d) else 0) * w T := by
      refine sum_congr rfl fun S hs => ?_
      rw [expand S hs, mul_sum]
      refine sum_congr rfl fun T _ => ?_
      by_cases h : T ⊆ S <;> simp [h]
    _ = ∑ T ∈ P.powersetCard d, (if T = P then (1:ℝ) else 0) * w T := by
      rw [sum_comm]
      refine sum_congr rfl fun T ht => ?_
      rw [← sum_mul, ← sum_filter, cancel T ht]
    _ = _ := by simp [ite_mul, mem_powersetCard]

