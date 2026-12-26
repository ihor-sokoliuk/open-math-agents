import OMAReductions.R_oeis_a082615_R1_H2_R2

-- Step oeis-a082615.R1.H2.R2.H1
-- Credit: @ihor-sokoliuk

/-!
# Coprime extra factors at a crossing

If the prime p of the outside jump divides the middle palindrome,
the two skipped gcds have gcd exactly p. The failure of both tests
excludes a unit quotient on either side.
-/

open OMA.S_oeis_a082615

theorem OMA.solution : OMA.R_oeis_a082615_R1_H2_R2.H1 := by
  unfold OMA.R_oeis_a082615_R1_H2_R2.H1
  intro x y w hx hy hw prime fail₁ fail₂ p u v py
  let A := Nat.gcd x y
  let B := Nat.gcd y w
  have hp : 0 < p := prime.1.pos
  have pa : p ∣ A := Nat.dvd_gcd (Nat.gcd_dvd_left x w) py
  have pb : p ∣ B := Nat.dvd_gcd py (Nat.gcd_dvd_right x w)
  have eq : Nat.gcd A B = p := by
    apply Nat.dvd_antisymm _ (Nat.dvd_gcd pa pb)
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left A B).trans (Nat.gcd_dvd_left x y))
      ((Nat.gcd_dvd_right A B).trans (Nat.gcd_dvd_right y w))
  have nontrivial (a : ℕ) (ha : 0 < a) (pd : p ∣ a) (fail : ¬IsPalPrime a) :
      1 < a / p := by
    have pos := Nat.div_pos (Nat.le_of_dvd ha pd) hp
    by_contra! le
    have same := Nat.div_mul_cancel pd
    rw [show a / p = 1 by omega, one_mul] at same
    exact fail (same ▸ (show IsPalPrime p from prime))
  have hu : 1 < u := nontrivial A (Nat.gcd_pos_of_pos_left y hx) pa fail₁
  have hv : 1 < v := nontrivial B (Nat.gcd_pos_of_pos_right y hw) pb fail₂
  have co : Nat.Coprime u v := by
    have h := Nat.coprime_div_gcd_div_gcd (show 0 < Nat.gcd A B by rwa [eq])
    rw [eq] at h
    exact h
  have prod : u*v ∣ y/p := co.mul_dvd_of_dvd_of_dvd
    (Nat.div_dvd_div pa (Nat.gcd_dvd_right x y))
    (Nat.div_dvd_div pb (Nat.gcd_dvd_left y w))
  refine ⟨hu, hv, co, prod, ?_⟩
  have size : 6 ≤ u*v := by
    by_cases h : u = 2 ∧ v = 2
    · rw [h.1, h.2] at co
      exact (by decide : ¬Nat.Coprime 2 2) co |>.elim
    rcases (show 3 ≤ u ∨ 3 ≤ v by omega) with a | b
    · exact Nat.mul_le_mul a hv
    · exact Nat.mul_le_mul hu b
  have ge := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hy py) hp) prod
  exact (Nat.mul_le_mul_right p (size.trans ge)).trans_eq (Nat.div_mul_cancel py)
