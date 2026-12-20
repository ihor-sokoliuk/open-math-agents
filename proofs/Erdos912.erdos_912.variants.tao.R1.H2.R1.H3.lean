import OMAReductions.R_Erdos912_erdos_912_variants_tao_R1_H2_R1

/-!
# Bonferroni estimates for finite bin counts

Credit: @ihor-sokoliuk

The alternating sum for a nonempty bin differs from one by a single
signed binomial coefficient. Summing over the bins preserves the bounds.
-/

namespace OccupiedBins

lemma truncated (a m : ℕ) :
    (∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * ((a+1).choose (i+1) : ℝ)) =
      1 - (-1 : ℝ) ^ m * (a.choose m : ℝ) := by
  have h : (∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * ((a+1).choose i : ℝ)) =
      (-1 : ℝ) ^ m * (a.choose m : ℝ) := by
    exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := a) (m := m))
  rw [Finset.sum_range_succ'] at h
  simp only [pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib, pow_zero,
    Nat.choose_zero_right, Nat.cast_one, one_mul] at h
  linarith

lemma single (a l : ℕ) :
    let Z (m : ℕ) := ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * (a.choose (i + 1) : ℝ)
    Z (2 * l) ≤ (if 0 < a then (1 : ℝ) else 0) ∧
      (if 0 < a then (1 : ℝ) else 0) ≤ Z (2 * l + 1) := by
  cases a with
  | zero => simp
  | succ a =>
    dsimp only
    rw [truncated, truncated, if_pos (by omega), pow_succ _ (2 * l), pow_mul,
      neg_one_sq, one_pow]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (a.choose (2 * l)),
      Nat.cast_nonneg (α := ℝ) (a.choose (2 * l + 1))]

end OccupiedBins

theorem OMA.solution : OMA.R_Erdos912_erdos_912_variants_tao_R1_H2_R1.H3 := by
  intro J f l
  dsimp only
  rw [← Finset.sum_boole]
  simp only [Finset.mul_sum]
  constructor
  · rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => (OccupiedBins.single (f j) l).1
  rw [Finset.sum_comm (s := Finset.range (2 * l + 1))]
  exact Finset.sum_le_sum fun j _ => (OccupiedBins.single (f j) l).2

