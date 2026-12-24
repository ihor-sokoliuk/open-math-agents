import OMAReductions.R_oeis_a246133_R1_H1_R1_H2_R2

/-!
# Finite product through quadratic order

Group the subsets in the product expansion by cardinality. Every subset
of size 3+i contributes a multiple of x³ with a factor x^i left over.
-/
-- Credit: @ihor-sokoliuk

open Finset OMA.R_oeis_a246133_R1_H1_R1_H2_R2

theorem OMA.solution : OMA.R_oeis_a246133_R1_H1_R1_H2_R2.H2 := by
  intro s D x hs E
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hs
  refine ⟨∑ i ∈ range n, x ^ i * E (3 + i), ?_⟩
  have h : (∏ j ∈ s, (x + D j)) = ∑ i ∈ range (s.card + 1), x ^ i * E i := by
    rw [prod_add (fun _ => x) D, sum_powerset]
    apply sum_congr rfl
    intro i _
    dsimp only [E]
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    rw [prod_const, (mem_powersetCard.mp ht).2]
  have h0 : E 0 = ∏ j ∈ s, D j := by simp [E, powersetCard_zero]
  rw [h, hn, show 2 + n + 1 = 3 + n by omega, sum_range_add]
  congr 1
  · simp [sum_range_succ, h0]
  · rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_add, mul_assoc]

