import OMAReductions.R_oeis_a244644_R1_H1_R1

/-!
# Integer enclosure certificates for the first 1025 indices

For n from 1 through 1024 a binary logarithm selects an exponent j.
Both inequalities are verified by integer arithmetic in the kernel.
Only the two inequalities matter, so no correctness property of the
selection method is required. The case n = 0 is handled directly.
-/
-- Credit: @ihor-sokoliuk

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem OMA.enclosure_certificates :
    (List.range 1024).all (fun i =>
      let t := 10 ^ (i+1)
      let j := Nat.log2 (287094 * t / 1000000) / 2
      decide (1000000 * 4^j ≤ 287094 * t ∧
        287096 * t + 110000 < 1000000 * 4^(j+1))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a244644_R1_H1_R1.H2 := by
  intro n k hn hpos
  have hl : (287094:ℝ) ≤ 1000000 * (Real.pi^3 / 108) := by
    have h := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le 3
    linarith
  have hu : 1000000 * (Real.pi^3 / 108) ≤ (287096:ℝ) := by
    have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le 3
    linarith
  have hb : 1000000 * (Real.pi^2 / 90) ≤ (110000:ℝ) := by
    have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le 2
    linarith
  cases n with
  | zero =>
    rw [pow_zero]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := k)]
  | succ i =>
    let j := Nat.log2 (287094 * 10^(i+1) / 1000000) / 2
    have htest := List.all_eq_true.mp OMA.enclosure_certificates i
      (List.mem_range.mpr (show i < 1024 by omega))
    have hcert : 1000000 * (4:ℕ)^j ≤ 287094 * 10^(i+1) ∧
        287096 * 10^(i+1) + 110000 < 1000000 * (4:ℕ)^(j+1) := of_decide_eq_true htest
    have h₁ : 1000000 * (4:ℝ)^j ≤ 287094 * 10^(i+1) := by exact_mod_cast hcert.1
    have h₂ : 287096 * (10:ℝ)^(i+1) + 110000 < 1000000 * (4:ℝ)^(j+1) := by
      exact_mod_cast hcert.2
    have hlow := mul_le_mul_of_nonneg_right hl (show 0 ≤ (10:ℝ)^(i+1) by positivity)
    have hhigh := mul_le_mul_of_nonneg_right hu (show 0 ≤ (10:ℝ)^(i+1) by positivity)
    have hjk : j+1 ≤ k := by
      by_contra! he
      have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (show k ≤ j by omega)
      linarith
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hjk
    linarith

