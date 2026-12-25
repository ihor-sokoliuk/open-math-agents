import OMAReductions.R_wp_filling_area_conjecture_R2_H2_R1
import Mathlib

/-!
# Cutting an odd directed walk at a repeated vertex
-/
-- Credit: @ihor-sokoliuk

open Finset
open scoped ENNReal

theorem OMA.solution : OMA.R_wp_filling_area_conjecture_R2_H2_R1.H2 := by
  intro B c n x hn hx hbad
  have rep : ∃ i j : ℕ, i < j ∧ j < n ∧ x i = x j := by
    by_contra h
    apply hbad
    intro i hi j hj e
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rcases lt_trichotomy i j with lt | eq | gt
    · exact False.elim (h ⟨i, j, lt, hj', e⟩)
    · exact eq
    · exact False.elim (h ⟨j, i, gt, hi', e.symm⟩)
  obtain ⟨i, j, hij, hj, e⟩ := rep
  let d := j - i
  let t := n - j
  let w := fun k => c (x k) (x (k + 1))
  have ij : i + d = j := by unfold d; omega
  have jn : j + t = n := by unfold t; omega
  have prefix_bound (a b : ℕ) (h : a ≤ b) :
      (∑ k ∈ range a, w k) ≤ ∑ k ∈ range b, w k :=
    sum_le_sum_of_subset (range_mono h)
  have hn' := Nat.odd_iff.mp hn
  by_cases odd : Odd d
  · refine ⟨d, fun k => x (i + k), by omega, odd, ?_, ?_, ?_⟩
    · show x (i + d) = x (i + 0)
      rw [ij, add_zero, e]
    · intro k hk
      exact ⟨i + k, by omega, rfl⟩
    · calc
        _ = ∑ k ∈ range d, w (i + k) := by simp only [w, add_assoc]
        _ ≤ (∑ k ∈ range i, w k) + ∑ k ∈ range d, w (i + k) := le_add_self
        _ = ∑ k ∈ range (i + d), w k := (sum_range_add w i d).symm
        _ ≤ _ := prefix_bound _ n (by omega)
  · have hpar := mt Nat.odd_iff.mpr odd
    let y := fun k => if k < i then x k else x (k + d)
    have prefix_val (k : ℕ) (hk : k ≤ i) : y k = x k := by
      rcases lt_or_eq_of_le hk with h | rfl
      · simp [y, h]
      · simp [y, ij, e]
    have suffix_val (k : ℕ) : y (i + k) = x (j + k) := by
      simp only [y, if_neg (by omega : ¬ i + k < i)]
      rw [show i + k + d = j + k by omega]
    refine ⟨i + t, y, by omega, Nat.odd_iff.mpr (by omega), ?_, ?_, ?_⟩
    · rw [suffix_val, jn, hx, prefix_val 0 (Nat.zero_le _)]
    · intro k hk
      by_cases h : k < i
      · exact ⟨k, by omega, prefix_val k h.le⟩
      · exact ⟨k + d, by omega, if_neg h⟩
    · let v := fun k => c (y k) (y (k + 1))
      have hhead : (∑ k ∈ range i, v k) = ∑ k ∈ range i, w k := by
        refine sum_congr rfl ?_
        intro k hk
        have h := mem_range.mp hk
        simp only [v, w, prefix_val k h.le, prefix_val (k + 1) h]
      have htail : (∑ k ∈ range t, v (i + k)) = ∑ k ∈ range t, w (j + k) := by
        simp only [v, w, add_assoc, suffix_val]
      change (∑ k ∈ range (i + t), v k) ≤ ∑ k ∈ range n, w k
      rw [sum_range_add, hhead, htail]
      exact (add_le_add (prefix_bound i j hij.le) le_rfl).trans_eq
        ((sum_range_add w j t).symm.trans (by rw [jn]))

