import OMAReductions.R_OeisA250131_conjecture_2_R1_H3_R2

-- Credit: @ihor-sokoliuk
/-!
# Decimal carries and the equality case of the length bound
-/

open Finset OMA.R_OeisA250131_conjecture_2_R1_H3_R2

theorem OMA.solution : OMA.R_OeisA250131_conjecture_2_R1_H3_R2.H1 := by
  intro L x hx
  constructor
  · have big : 3*x < 10^(L+1) := by rw [pow_succ]; omega
    have small : x < 10^(L+1) := by omega
    have split (i : ℕ) :
        3*x / 10^(i+1) = 3*(x % 10^(i+1)) / 10^(i+1) + 3*(x / 10^(i+1)) := by
      have eq : 3*x = 3*(x % 10^(i+1)) + 10^(i+1)*(3*(x / 10^(i+1))) := by
        rw [mul_left_comm (10^(i+1)) 3, ← mul_add, Nat.mod_add_div]
      conv_lhs => rw [eq]
      rw [Nat.add_mul_div_left _ _ (by positivity)]
    have h3 := floors L (3*x) big
    simp only [split, sum_add_distrib, ← mul_sum] at h3
    have h := floors L x small
    omega
  · induction L generalizing x with
    | zero =>
      have : x = 0 := by rw [pow_zero] at hx; omega
      simp [this]
    | succ L ih =>
      rw [pow_succ] at hx ⊢
      have hs : x / 10 < 10^L := (Nat.div_lt_iff_lt_mul (by decide)).mpr hx
      obtain ⟨le, eq⟩ := ih (x / 10) hs
      rw [units x]
      have := Nat.mod_add_div x 10
      constructor
      · omega
      intro h
      have he := eq (by omega)
      omega
