import OMAReductions.R_oeis_a128318_R1_H2_R1

-- Credit: @ihor-sokoliuk
/-!
# Coefficient expansion over binary trees

The constant term argument follows the parent reduction
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a128318.R1.lean
-/

open PowerSeries BinaryTree Finset OMA.S_oeis_a128318 OMA.R_oeis_a128318_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a128318_R1_H2_R1.H1 := by
  unfold H1
  intro w m
  have leaf (k : ℕ) : w BinaryTree.nil k = 1 := rfl
  have node (a b : BinaryTree Unit) (k : ℕ) :
      w (BinaryTree.node () a b) k = (k+1)*(w a (k+1)*w b (k+1)) := rfl
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro d k md
    cases m with
    | zero =>
      rw [treesOfNumNodesEq_zero, sum_singleton, leaf k]
      cases d with
      | zero => simp [OMA.S_oeis_a128318.trunc]
      | succ d =>
        rw [OMA.S_oeis_a128318.trunc, map_add, coeff_one, if_pos rfl]
        have hz : coeff 0 (C (k+1) * X * (OMA.S_oeis_a128318.trunc d (k+1))^2) = 0 := by
          rw [coeff_zero_eq_constantCoeff, map_mul, map_mul, constantCoeff_X, mul_zero, zero_mul]
        rw [hz, add_zero]
    | succ m =>
      cases d with
      | zero => omega
      | succ d =>
        rw [root_step, tree_step w node]
        congr 1
        apply sum_congr rfl
        intro j hj
        rw [mem_range] at hj
        rw [ih j hj d (k+1) (by omega), ih (m-j) (by omega) d (k+1) (by omega)]
