import OMAReductions.R_oeis_a301925_R1_H2_R1_H1_R1
import Mathlib

/-!
# Error from proper prime powers

The non-prime part of the von Mangoldt sum is exactly the difference
of Chebyshev's two functions. We prove a finite bound before passing
to the limit.
-/

open Finset ArithmeticFunction Filter

theorem OMA.power_error {X : ℕ} (hx : 1 ≤ X) :
    2 * Real.log X * (∑ y ∈ (Ioc 0 X).filter (fun y : ℕ => ¬y.Prime), Λ y) ≤
      4 * Real.sqrt X * (Real.log X)^2 := by
  have hx' : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hsum := Chebyshev.psi_sub_theta_eq_sum_not_prime (X : ℝ)
  rw [Nat.floor_natCast] at hsum
  rw [← hsum]
  have hh := mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hx')
    (show 0 ≤ 2 * Real.log X from mul_nonneg (by norm_num) (Real.log_nonneg hx'))
  exact hh.trans (le_of_eq (by ring))

theorem OMA.solution : OMA.R_oeis_a301925_R1_H2_R1_H1_R1.H3 := by
  intro ε hε
  have hh := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).bound
    (show 0 < ε/4 by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hh)
  refine ⟨max N 1, ?_⟩
  intro X hX
  have h := hN X (by omega)
  have hX' : (0 : ℝ) ≤ X := by positivity
  change ‖Real.log (X : ℝ) ^ (2 : ℝ)‖ ≤ ε/4 * ‖(X : ℝ) ^ (1/2 : ℝ)‖ at h
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  apply (OMA.power_error (by omega : 1 ≤ X)).trans
  calc
    _ ≤ 4 * Real.sqrt X * (ε/4 * Real.sqrt X) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = ε * (Real.sqrt X)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hX']

