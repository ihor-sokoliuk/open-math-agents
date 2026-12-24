import OMAReductions.R_oeis_a394263_R1_H2_R1_H2_R2

/-!
# Earlier-prefix bound for an exact return to uniformity

At an earlier index j, each count is at most its final value t. The
nonnegative deficits t−freq(j,d) sum to k−j. Bounding the sum of their
squares by (k−j)^2 and expanding gives the claimed interval criterion.
-/
-- Credit: @ihor-sokoliuk

open Finset OMA.S_oeis_a394263 OMA.R_oeis_a394263_R1_H2_R1_H2_R2

theorem OMA.solution : OMA.R_oeis_a394263_R1_H2_R1_H2_R2.H2 := by
  intro j k t hj hk hu
  let D (d : ℕ) := (t : ℤ) - freq j d
  have hn (d : ℕ) (hd : d ∈ range 10) : 0 ≤ D d := by
    have h : freq j d ≤ freq k d := by
      unfold freq
      exact card_le_card (filter_subset_filter _ (range_mono hj))
    rw [hu d hd] at h
    unfold D
    omega
  have hsum : (∑ d ∈ range 10, D d) = (k:ℤ) - j := by
    have hs : ∑ d ∈ range 10, (freq j d : ℤ) = j := by exact_mod_cast count_digits j
    unfold D
    rw [sum_sub_distrib, hs, sum_const, card_range, nsmul_eq_mul]
    omega
  have he := sum_sq_le_sq_sum_of_nonneg hn
  rw [hsum, show (∑ d ∈ range 10, (D d)^2) =
      10*(t : ℤ)^2 - 2*t*j + ((∑ d ∈ range 10, (freq j d)^2 : ℕ) : ℤ)
        from deficit_square j t] at he
  have hgoal : 10 * ((∑ d ∈ range 10, (freq j d)^2 : ℕ) : ℤ) ≤
      (j : ℤ)^2 + 9 * ((k-j : ℕ) : ℤ)^2 := by
    rw [Nat.cast_sub hj]
    have hkt : (k : ℤ) = 10*t := by exact_mod_cast hk
    rw [hkt] at he ⊢
    linarith
  exact_mod_cast hgoal

