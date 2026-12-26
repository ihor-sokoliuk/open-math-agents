import OMAReductions.R_oeis_a331544_R1_H1_R2

-- Step oeis-a331544.R1.H1.R2.H1
-- Credit: @ihor-sokoliuk

/-!
# Bonferroni bounds from the last binomial coefficient
For a nonempty set of blockers the truncated sum has a known sign, even
when the truncation index goes beyond the size of the blocker set.
-/

open Finset

namespace OMA.VoidMoments

theorem last_term (n t : ℕ) :
    (∑ r ∈ range (t+1), (-1:ℝ)^r * ((n+1).choose r : ℝ)) =
      (-1:ℝ)^t * (n.choose t : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

theorem sandwich (n k : ℕ) :
    let f := fun t => ∑ r ∈ range (t+1), (-1:ℝ)^r * (n.choose r : ℝ)
    let v := if n = 0 then (1:ℝ) else 0
    f (2*k+1) ≤ v ∧ v ≤ f (2*k) := by
  intro f v
  cases n with
  | zero =>
    have eq (t : ℕ) : f t = 1 := by
      unfold f
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos t))]
      · simp
      intro i _ hi
      rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
      simp
    simp [eq, v]
  | succ n =>
    unfold f v
    rw [last_term, last_term, pow_succ, pow_mul]
    norm_num

end OMA.VoidMoments

theorem OMA.solution : OMA.R_oeis_a331544_R1_H1_R2.H1 := by
  intro S m N k M F V
  let f := fun t i j : ℕ => ∑ r ∈ range (t+1), (-1:ℝ)^r * ((m i j).choose r : ℝ)
  have swap (t : ℕ) : F t = (∑ i ∈ range N, ∑ j ∈ S i, f t i j) / N := by
    unfold F M f
    simp_rw [← mul_div_assoc, mul_sum]
    rw [← sum_div, sum_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [swap, swap]
  constructor
  · exact div_le_div_of_nonneg_right
      (sum_le_sum fun i _ => sum_le_sum fun j _ =>
        (OMA.VoidMoments.sandwich (m i j) k).1) (by positivity)
  · exact div_le_div_of_nonneg_right
      (sum_le_sum fun i _ => sum_le_sum fun j _ =>
        (OMA.VoidMoments.sandwich (m i j) k).2) (by positivity)
