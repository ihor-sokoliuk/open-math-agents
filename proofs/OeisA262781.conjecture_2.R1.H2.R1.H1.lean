import OMAReductions.R_OeisA262781_conjecture_2_R1_H2_R1

-- Credit: @ihor-sokoliuk

/-! # Exact elimination of the square coordinate in A262781 -/

open Finset OMA.R_OeisA262781_conjecture_2_R1_H2_R1

namespace OMA.SquareCount262781

lemma count_square (n A : ℕ) :
    (∑ x ∈ range (n + 1), if x ^ 2 + A = n then 1 else 0) =
      if A + (n - A).sqrt ^ 2 = n then 1 else 0 := by
  by_cases h : A + (n - A).sqrt ^ 2 = n
  · rw [if_pos h, sum_eq_single (n - A).sqrt]
    · rw [if_pos (by omega)]
    · intro x _ hx
      apply if_neg
      intro he
      apply hx
      rw [show n - A = x ^ 2 by omega, Nat.sqrt_eq']
    · intro hn
      apply False.elim
      exact hn (mem_range.mpr (by have := Nat.sqrt_le_self (n - A); omega))
  · rw [if_neg h]
    apply sum_eq_zero
    intro x _
    exact if_neg fun he => h (square_test (x := x) (by omega))

end OMA.SquareCount262781

theorem OMA.solution : OMA.R_OeisA262781_conjecture_2_R1_H2_R1.H1 := by
  intro n
  unfold OeisA262781.a
  rw [card_filter, sum_product, sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_comm, ← Ico_filter_le_of_left_le (mem_Ico.mp hy).1, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  have hy' : (y ^ 2).totient = y * y.totient := by
    rw [pow_two, totient_scale (mem_Ico.mp hy).1 (dvd_refl y)]
  have hz' : (z ^ 2).totient = z * z.totient := by
    by_cases hz : 0 < z
    · rw [pow_two, totient_scale hz (dvd_refl z)]
    · simp [show z = 0 by omega]
  by_cases h : y ≤ z
  · rw [if_pos h]
    by_cases hp : y.Prime ∨ z.Prime
    · simpa only [h, hp, true_and, hy', hz', add_assoc] using
        OMA.SquareCount262781.count_square n (y * y.totient + z * z.totient)
    · simp [hp]
  · simp [h]
