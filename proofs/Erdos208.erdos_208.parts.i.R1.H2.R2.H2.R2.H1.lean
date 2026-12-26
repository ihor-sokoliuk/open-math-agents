import OMAReductions.R_Erdos208_erdos_208_parts_i_R1_H2_R2_H2_R2

-- Credit: @ihor-sokoliuk
/-!
# Finite window estimates

Count by starting position for the upper bound. For the lower bound,
retain a single length with all the starts supplied by a long gap.
-/

open Finset OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R2_H2_R2.H1 := by
  unfold H1
  intro P inst X r T A
  constructor
  · intro hits
    have triple : 3*A ≤ 3*X^2 := by
      unfold A
      rw [sum_by_start, mul_sum]
      calc
        _ ≤ ∑ _s ∈ Ico X (4*X), X := by
          apply sum_le_sum
          intro s hs
          obtain ⟨y,hy,hit,bound⟩ := hits s hs
          exact le_trans (Nat.mul_le_mul_left 3 (start_estimate P r T hy hit)) bound
        _ = _ := by
          rw [sum_const, smul_eq_mul, Nat.card_Ico,
            show 4*X-X = 3*X by omega]
          ring
    omega
  · intro x hx h hh le gap
    have count := many_starts P hx le gap
    unfold A
    rw [pow_succ]
    exact le_trans (Nat.mul_le_mul_left _ count)
      (single_le_sum (f := fun t : ℕ => t^r *
        #{s ∈ Ico X (4*X) | ∀ y ∈ Ioc s (s+t), ¬ P y})
        (fun _ _ => Nat.zero_le _) hh)
