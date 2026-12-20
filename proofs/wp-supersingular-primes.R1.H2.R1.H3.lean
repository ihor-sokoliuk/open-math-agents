import OMAReductions.R_wp_supersingular_primes_R1_H2_R1

open Finset OMA.R_wp_supersingular_primes_R1_H2_R1

/-- Split at the eighth root. Below that point the trivial count loses
at most 16 times the fourth root after multiplication by the logarithm. -/
theorem OMA.solution : OMA.R_wp_supersingular_primes_R1_H2_R1.H3 := by
  intro s N hN
  let t := Real.sqrt (Real.sqrt (Real.sqrt N))
  have ht : 1 ≤ t := by
    simp only [t, Real.one_le_sqrt]
    exact_mod_cast hN
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have htlog : Real.log N = 8 * Real.log t := by
    dsimp [t]
    rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
      Real.log_sqrt (by positivity)]
    ring
  let small := s.filter fun p : ℕ => (p : ℝ) ≤ t
  let large := s.filter fun p : ℕ => ¬ (p : ℝ) ≤ t
  have hc : (small.card : ℝ) ≤ 2*t := by
    have hs : small ⊆ range (⌊t⌋₊+1) := by
      intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.mp hp).2))
    have h := card_le_card hs
    rw [card_range] at h
    calc
      _ ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h
      _ ≤ _ := by push_cast; linarith [Nat.floor_le ht0.le]
  have hsmall : (∑ _p ∈ small, Real.log N) ≤ 16 * Real.sqrt (Real.sqrt N) := by
    rw [sum_const, nsmul_eq_mul]
    calc
      _ ≤ 2*t * (8*t) := mul_le_mul hc
        (by rw [htlog]; linarith [Real.log_le_sub_one_of_pos ht0])
        (log_nat_nonneg N) (by positivity)
      _ = 16*t^2 := by ring
      _ = _ := by rw [show t^2 = _ from Real.sq_sqrt (by positivity : 0 ≤ Real.sqrt (Real.sqrt N))]
  have hlarge : (∑ _p ∈ large, Real.log N) ≤ 8 * ∑ p ∈ s, Real.log p := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show large ⊆ s from filter_subset _ s)
      (fun p _ _ => mul_nonneg (by norm_num) (log_nat_nonneg p)))
    apply sum_le_sum
    intro p hp
    rw [htlog]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log ht0 (lt_of_not_ge (mem_filter.mp hp).2).le) (by norm_num)
  have h := add_le_add hsmall hlarge
  rw [show (∑ _p ∈ small, Real.log N) + ∑ _p ∈ large, Real.log N =
      ∑ _p ∈ s, Real.log N from sum_filter_add_sum_filter_not s (fun p => (p : ℝ) ≤ t) (fun _ => Real.log N),
      sum_const, nsmul_eq_mul] at h
  exact h
