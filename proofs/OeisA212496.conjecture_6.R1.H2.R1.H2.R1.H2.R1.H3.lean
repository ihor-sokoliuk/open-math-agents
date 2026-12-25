import OMAReductions.R_OeisA212496_conjecture_6_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Finite Abel summation and the exact Cesàro mean for A212496
-/
-- Credit: @ihor-sokoliuk

open Finset OeisA212496
open scoped ArithmeticFunction.Omega

theorem OMA.solution : OMA.R_OeisA212496_conjecture_6_R1_H2_R1_H2_R1_H2_R1.H3 := by
  have step (n : ℕ) :
      (b (n + 1) : ℝ) = (b n : ℝ) +
        ((a (n + 1) : ℝ) - (a n : ℝ)) / ((n : ℝ) + 1) := by
    unfold a b
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1),
        sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    by_cases h : (n + 1 + Ω (n + 1)) % 2 = 0 <;> simp [h]
  constructor
  · intro u v huv
    induction v, huv using Nat.le_induction with
    | base => simp
    | succ v hv ih =>
      rw [sum_Ico_succ_top hv, ← ih]
      dsimp only
      rw [step, Nat.cast_add, Nat.cast_one]
      ring
  · have total (n : ℕ) : (∑ k ∈ range n, (b k : ℝ)) =
        (n : ℝ) * (b n : ℝ) - (a n : ℝ) := by
      induction n with
      | zero => simp [a]
      | succ n ih =>
        rw [sum_range_succ, ih, step, Nat.cast_add, Nat.cast_one, mul_add,
            mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
        ring
    intro n hn
    dsimp only
    rw [total]
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp

