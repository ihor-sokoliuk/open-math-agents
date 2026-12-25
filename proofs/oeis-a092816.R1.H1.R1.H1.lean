import OMAReductions.R_oeis_a092816_R1_H1_R1

-- Credit: @ihor-sokoliuk

/-! At most x distinct positive integers lie at or below a real threshold x.
Above the threshold n^(1−δ), every squared logarithm contributes at
least (1−δ)² times the squared logarithm at n. -/

open Finset

theorem OMA.solution : OMA.R_oeis_a092816_R1_H1_R1.H1 := by
  intro n s hn hs δ hd hd' W U
  have hnr : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hlog := Real.log_nonneg hnr
  constructor
  · calc
      W ≤ ∑ _p ∈ s, Real.log (n : ℝ)^2 := by
        apply sum_le_sum
        intro p hp
        have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (hs p hp).1
        have hp2 : (p : ℝ) ≤ n := by exact_mod_cast (hs p hp).2.le
        exact pow_le_pow_left₀ (Real.log_nonneg hp1)
          (Real.log_le_log (by linarith) hp2) 2
      _ = U := by rw [sum_const, nsmul_eq_mul]
  · let x := (n : ℝ)^(1-δ)
    have hx : 0 < x := Real.rpow_pos_of_pos hn0 _
    have sub : (s.filter (fun p : ℕ => (p : ℝ) ≤ x)) ⊆ Icc 1 ⌊x⌋₊ := by
      intro p hp
      obtain ⟨hp, hpx⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(hs p hp).1, (Nat.le_floor_iff hx.le).mpr hpx⟩
    have hcard : ((s.filter (fun p : ℕ => (p : ℝ) ≤ x)).card : ℝ) ≤ x := by
      have hc := card_le_card sub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hx.le)
    have point (p : ℕ) (hp : p ∈ s) :
        (1-δ)^2 * Real.log (n : ℝ)^2 ≤
        Real.log (p : ℝ)^2 + (if (p : ℝ) ≤ x then Real.log (n : ℝ)^2 else 0) := by
      split
      · have hsq : (1-δ)^2 ≤ 1 := by nlinarith
        exact (mul_le_of_le_one_left (sq_nonneg _) hsq).trans
          (le_add_of_nonneg_left (sq_nonneg _))
      · rename_i hpx
        have h := Real.log_le_log hx (le_of_not_ge hpx)
        dsimp only [x] at h
        rw [Real.log_rpow hn0] at h
        rw [add_zero, ← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hd') hlog) h 2
    have hsum := sum_le_sum point
    rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← sum_filter, sum_const,
      nsmul_eq_mul] at hsum
    calc
      (1-δ)^2 * U = (s.card : ℝ) * ((1-δ)^2 * Real.log (n : ℝ)^2) := by
        dsimp only [U]
        ring
      _ ≤ _ := hsum.trans (add_le_add_right
        (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)) _ )
