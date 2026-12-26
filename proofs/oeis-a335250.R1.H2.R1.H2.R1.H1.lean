import OMAReductions.R_oeis_a335250_R1_H2_R1_H2_R1

-- Step oeis-a335250.R1.H2.R1.H2.R1.H1
-- Credit: @ihor-sokoliuk

/-!
# Restoring the odd-prime midpoint

Reflect p about n inside the full range 0,...,2n. The two orientations
put the diagonal into the unordered sum twice, so restore it once on
the ordered side. The test excludes 2 even at n=2.
-/

open Finset OMA.S_oeis_a335250

theorem OMA.solution : OMA.R_oeis_a335250_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a335250_R1_H2_R1_H2_R1.H1
  intro O n
  let a := fun p : ℕ =>
    if p.Prime ∧ p ≠ 2 ∧ (2*n-p).Prime ∧ 2*n-p ≠ 2 then 1 else 0
  let u := fun p : ℕ =>
    if p.Prime ∧ p ≠ 2 ∧ (2*n-p).Prime ∧ 2*n-p ≠ 2 ∧ p ≤ 2*n-p then 1 else 0
  let e := if n.Prime ∧ n ≠ 2 then 1 else 0
  have row (p : ℕ) (hp : p ∈ range (2*n+1)) :
      a p + (if p = n then e else 0) = u p + u (2*n-p) := by
    rw [mem_range] at hp
    have back : 2*n-(2*n-p) = p := by omega
    rcases lt_trichotomy p n with h | h | h
    · simp [a, u, back, h.ne, show p ≤ 2*n-p by omega, show ¬2*n-p ≤ p by omega]
    · subst p
      simp only [a, u, e, show 2*n-n = n by omega, le_refl, and_true, if_true]
      split_ifs <;> first | rfl | tauto
    · simp only [a, u, back, if_neg h.ne', show ¬p ≤ 2*n-p by omega,
        show 2*n-p ≤ p by omega, and_true, and_false, if_false, zero_add, add_zero]
      simp [and_assoc, and_comm]
  have agg := sum_congr (s₁ := range (2*n+1)) rfl row
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' _ n, if_pos (mem_range.mpr (by omega))] at agg
  have reflected : (∑ p ∈ range (2*n+1), u (2*n-p)) = ∑ p ∈ range (2*n+1), u p :=
    sum_range_reflect u (2*n+1)
  rw [reflected, ← two_mul] at agg
  unfold O G
  rw [card_filter, card_filter]
  exact agg
