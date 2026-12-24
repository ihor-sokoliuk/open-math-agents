import OMAReductions.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1_H2_R1

-- Credit: @ihor-sokoliuk

/-! Count ordered-by-rank pairs in each window and then switch the summation order. -/

open Finset

private theorem choose_filter (b : ℕ → Prop) [DecidablePred b] (M : ℕ) :
    ((range M).filter b).card.choose 2 =
      ∑ i ∈ range M, ∑ j ∈ range i, if b i ∧ b j then 1 else 0 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [range_add_one, filter_insert, sum_insert (notMem_range_self)]
    by_cases hm : b m
    · rw [if_pos hm, card_insert_of_notMem (by simp), Nat.choose_succ_succ' _ 1,
        Nat.choose_one_right]
      simp only [hm, true_and, sum_boole, Nat.cast_id, ih]
    · simp [hm, ih]

theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1_H2_R1.H1 := by
  intro a ha M H
  simp_rw [choose_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_boole]
  have hji := ha (mem_range.mp hj)
  have hiM := ha (mem_range.mp hi)
  have he : ((range (a M + H)).filter fun t =>
      (a i ≤ t ∧ t ≤ a i + H) ∧ (a j ≤ t ∧ t ≤ a j + H)) = Icc (a i) (a j + H) := by
    ext t
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  rw [he, Nat.cast_id, Nat.card_Icc]
  omega
