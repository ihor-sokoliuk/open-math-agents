import OMAReductions.R_oeis_a261878_R1_H1_R2
import Mathlib

/-!
# Clearing only the prime-free units of a finite reciprocal sum
-/
-- Credit: @ihor-sokoliuk

open Finset

theorem OMA.solution : OMA.R_oeis_a261878_R1_H1_R2.H2 := by
  intro T w p e d hp hd pos bound
  let u := fun i : ℕ => i / p ^ i.factorization p
  let U := ∏ i ∈ T, u i
  let q := ∑ i ∈ T, (w i : ℚ) / i
  let A := ∑ i ∈ T, w i * (p : ℤ) ^ (e - i.factorization p) * ∏ j ∈ T.erase i, (u j : ℤ)
  change q.den.factorization p ≤ d ↔ (p : ℤ) ^ (e - d) ∣ A
  have un (i : ℕ) (hi : i ∈ T) : u i ≠ 0 := (Nat.ordCompl_pos p (pos i hi)).ne'
  have nz : U ≠ 0 := prod_ne_zero_iff.mpr un
  have free : U.factorization p = 0 := by
    unfold U
    rw [Nat.factorization_prod_apply un]
    exact sum_eq_zero fun i hi => Nat.factorization_eq_zero_of_not_dvd
      (Nat.not_dvd_ordCompl hp (pos i hi))
  have clearSum : q * ((p ^ e * U : ℕ) : ℚ) = (A : ℚ) := by
    unfold q A
    rw [sum_mul, Int.cast_sum]
    refine sum_congr rfl ?_
    intro i hi
    have h : p ^ e * U = i * (p ^ (e - i.factorization p) * ∏ j ∈ T.erase i, u j) := by
      calc
        _ = (p ^ i.factorization p * p ^ (e - i.factorization p)) *
            (u i * ∏ j ∈ T.erase i, u j) := by
          rw [← pow_add, Nat.add_sub_of_le (bound i hi), mul_prod_erase _ _ hi]
        _ = (p ^ i.factorization p * u i) *
            (p ^ (e - i.factorization p) * ∏ j ∈ T.erase i, u j) := by ring
        _ = _ := by rw [show p ^ i.factorization p * u i = i from Nat.ordProj_mul_ordCompl_eq_self i p]
    rw [h]
    push_cast
    rw [← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast pos i hi)]
    ring
  have denom (n : ℕ) (hn : n ≠ 0) : q.den ∣ n ↔ ∃ z : ℤ, q * n = (z : ℚ) := by
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨q.num * k, ?_⟩
      push_cast
      rw [← mul_assoc, Rat.mul_den_eq_num]
    · rintro ⟨z, hz⟩
      have eq : q = Rat.divInt z n := by
        rw [Rat.divInt_eq_div, Int.cast_natCast]
        exact (eq_div_iff (by exact_mod_cast hn)).mpr hz
      rw [eq]
      exact Int.natCast_dvd_natCast.mp (Rat.den_dvd z n)
  have nn (k : ℕ) : p ^ k * U ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) nz
  have big := (denom _ (nn e)).mpr ⟨A, clearSum⟩
  have small : q.den ∣ p ^ d * U ↔ q.den.factorization p ≤ d := by
    rw [← Nat.factorization_le_iff_dvd q.den_ne_zero (nn d), Finsupp.le_def]
    constructor
    · intro h
      simpa [Nat.factorization_mul (pow_ne_zero d hp.ne_zero) nz,
        hp.factorization_self, free] using h p
    · intro h r
      by_cases hr : r = p
      · subst r
        simpa [Nat.factorization_mul (pow_ne_zero d hp.ne_zero) nz,
          hp.factorization_self, free] using h
      have hb := (Nat.factorization_le_iff_dvd q.den_ne_zero (nn e)).mpr big r
      simpa [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) nz,
        hp.factorization_pow, Finsupp.single_apply, Ne.symm hr] using hb
  have scale : (p : ℚ) ^ (e - d) * (q * ((p ^ d * U : ℕ) : ℚ)) = A := by
    rw [← clearSum, show p ^ e * U = p ^ (e - d) * (p ^ d * U) by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]]
    push_cast
    ring
  rw [← small, denom _ (nn d)]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [hz] at scale
    exact_mod_cast scale.symm
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (e - d) (show (p : ℚ) ≠ 0 by exact_mod_cast hp.ne_zero))
    rw [scale]
    exact_mod_cast hz

