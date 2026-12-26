import OMAReductions.R_oeis_a054414_R1_H1_R2

-- Credit: @ihor-sokoliuk
/-!
# Counts of ternary suffix classes in translated exponent blocks
-/

open Finset OMA.R_oeis_a054414_R1_H1_R2
open scoped Classical

theorem OMA.solution : OMA.R_oeis_a054414_R1_H1_R2.H1 := by
  intro A W r b
  let F := fun s t => if W s t then 1 else (0 : ℕ)
  let R := fun s => ((range (486*3^s)).filter (W s)).card
  have sumR (s : ℕ) : R s = ∑ t ∈ range (486*3^s), F s t := by
    unfold R F
    rw [Finset.sum_boole, Nat.cast_id]
  have double (s : ℕ) : R (s+1) = 2 * R s := by
    let M := 486*3^s
    have eq : 486*3^(s+1) = M + M + M := by unfold M; rw [pow_succ]; ring
    rw [sumR, sumR, eq, sum_range_add, sum_range_add, ← sum_add_distrib,
      ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro t _
    rw [Nat.add_comm M t, Nat.add_comm (M+M) t, ← Nat.add_assoc t]
    exact children A s t
  have card : R r = R 0 * 2^r := by
    induction r with
    | zero => simp
    | succ s ih => rw [double, ih, pow_succ]; ring
  rw [Nat.filter_Ico_card_eq_of_periodic b _ _ (periodic A r), Nat.count_eq_card_filter_range]
  simpa only [R, pow_zero, mul_one] using card
