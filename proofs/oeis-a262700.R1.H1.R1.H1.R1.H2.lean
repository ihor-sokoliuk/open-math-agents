import OMAReductions.R_oeis_a262700_R1_H1_R1_H1_R1
import Mathlib

/-!
# Quadratic decay and a uniform tail
The local telescoping comparison adapts @kumagi's budget estimate.
-/
-- Credit: @ihor-sokoliuk

open Filter Finset

private theorem tail_finite {f : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (bound : ∀ d : ℕ, |f d| ≤ K / (d : ℝ)^2) {X Y : ℕ} (hXY : X+1 ≤ Y) :
    |∑ d ∈ Ico (X+1) Y, f d| ≤ 2*K/((X : ℝ)+1) := by
  let g := fun d : ℕ => -(2*K/(d : ℝ))
  calc
    _ ≤ ∑ d ∈ Ico (X+1) Y, |f d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Ico (X+1) Y, (g (d+1) - g d) := by
      apply sum_le_sum
      intro d hd
      have h : (1 : ℝ) ≤ d := by
        exact_mod_cast (show 1 ≤ d by have := (mem_Ico.mp hd).1; omega)
      have hd' : (0 : ℝ) < d := by linarith
      apply (bound d).trans
      unfold g
      push_cast
      field_simp
      nlinarith
    _ = g Y - g (X+1) := sum_Ico_sub g hXY
    _ ≤ _ := by
      have neg : g Y ≤ 0 := neg_nonpos.mpr (by positivity)
      simp only [g, Nat.cast_add, Nat.cast_one] at neg ⊢
      linarith

theorem OMA.solution : OMA.R_oeis_a262700_R1_H1_R1_H1_R1.H2 := by
  intro f K hK bound
  have hzero : f 0 = 0 := by simpa using bound 0
  have hsum : Summable f := by
    have hg := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left K
    refine hg.of_norm_bounded fun d => ?_
    rw [Real.norm_eq_abs, ← mul_div_assoc, mul_one]
    exact bound d
  refine ⟨hsum, fun X => ?_⟩
  have hi : Icc 1 X = Ico 1 (X+1) := by ext; simp
  rw [hi, sum_Ico_eq_sub f (by omega), sum_range_one, hzero, sub_zero]
  apply le_of_tendsto ((hsum.hasSum.tendsto_sum_nat.sub_const _).abs)
  filter_upwards [eventually_ge_atTop (X+1)] with Y hY
  rw [← sum_Ico_eq_sub f hY]
  exact tail_finite hK bound hY

