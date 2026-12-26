import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Ordered pairs in the same color class, with the diagonal removed
-/
-- Credit: @ihor-sokoliuk

open Finset

private theorem one_partition (S : Finset ℕ) (q : ℕ) (f : ℕ → ℕ)
    (h : ∀ x ∈ S, f x < q) :
    (∑ x ∈ S, ((S.erase x).filter fun y => f y = f x).card) =
    ∑ r ∈ range q,
      let u := (S.filter fun y => f y = r).card
      u * (u-1) := by
  have hm : ∀ x ∈ S, f x ∈ range q := fun x hx => mem_range.mpr (h x hx)
  let w := fun r => (S.filter fun y => f y = r).card - 1
  calc
    _ = ∑ x ∈ S, w (f x) := by
      refine sum_congr rfl fun x hx => ?_
      rw [filter_erase]
      exact card_erase_of_mem (show x ∈ S.filter (fun y => f y = f x) from mem_filter.mpr ⟨hx, rfl⟩)
    _ = ∑ r ∈ range q, ∑ _x ∈ S.filter (fun y => f y = r), w r :=
      (sum_fiberwise_of_maps_to' hm w).symm
    _ = _ := by simp only [sum_const, smul_eq_mul, w]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2.H2 := by
  intro S Q c h
  calc
    _ = ∑ x ∈ S, ∑ q ∈ Q, ((S.erase x).filter fun y => c q y = c q x).card := by
      refine sum_congr rfl fun x _ => ?_
      simp only [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun q hq => one_partition S q (c q) (h q hq)

