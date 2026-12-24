import OMAReductions.R_OeisA92243_conjecture3_R1_H2_R2

-- Credit: @ihor-sokoliuk

/-! # Exact telescoping of threshold crossings for any sequence -/

open Finset

namespace OMA.Threshold92243

lemma step (T x y : ℕ) :
    ((y : ℤ) - x).sign =
      (if x ≤ T ∧ y ≤ T then ((y : ℤ) - x).sign else 0) +
      (if T < x ∧ T < y then ((y : ℤ) - x).sign else 0) +
      (if T < y then 1 else 0) - (if T < x then 1 else 0) := by
  rcases lt_trichotomy x y with h | h | h
  · rw [Int.sign_eq_one_of_pos (by omega)]
    split_ifs <;> omega
  · subst y
    simp
  · rw [Int.sign_eq_neg_one_of_neg (by omega)]
    split_ifs <;> omega

end OMA.Threshold92243

theorem OMA.solution : OMA.R_OeisA92243_conjecture3_R1_H2_R2.H1 := by
  intro g T m n hmn
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have le : m + 1 ≤ n + 1 := by omega
    rw [sum_Icc_succ_top le, sum_Icc_succ_top le, sum_Icc_succ_top le, ih,
      Nat.add_sub_cancel]
    conv_lhs => rw [OMA.Threshold92243.step T (g n) (g (n + 1))]
    ring
