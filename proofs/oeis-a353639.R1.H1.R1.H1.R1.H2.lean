import OMAReductions.R_oeis_a353639_R1_H1_R1_H1_R1
import Mathlib

/-!
# An odd square passing the deficiency test has at least two prime factors
-/
-- Credit: @ihor-sokoliuk

open ArithmeticFunction Finset

theorem OMA.solution : OMA.R_oeis_a353639_R1_H1_R1_H1_R1.H2 := by
  intro s hs h1 ht
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show s ≠ 1 by omega)
  let e := s.factorization q
  let x := q ^ e
  let y := s / x
  have he : 0 < e := hq.factorization_pos_of_dvd (by omega) hd
  have hx : 1 < x := one_lt_pow₀ hq.one_lt he.ne'
  have hy : 0 < y := Nat.ordCompl_pos q (by omega : s ≠ 0)
  have fact : s = x * y := (Nat.ordProj_mul_ordCompl_eq_self s q).symm
  have hc : Nat.Coprime x y := (Nat.coprime_ordCompl hq (by omega : s ≠ 0)).pow_left e
  refine ⟨x, y, hx, ?_, fact, hc⟩
  by_contra! hsmall
  have hsx : s = q ^ e := by rw [fact, show y = 1 by omega, mul_one]
  let z := ∑ k ∈ range (e * 2), q ^ k
  have hg : sigma 1 (s ^ 2) = q * z + 1 := by
    rw [hsx, ← pow_mul, sigma_one_apply_prime_pow hq, sum_range_succ', pow_zero]
    simp only [pow_succ', z, mul_sum]
  have cop : Nat.Coprime q (sigma 1 (s ^ 2)) := by
    rw [hg, Nat.coprime_mul_left_add_right]
    simp
  have gcd : Nat.gcd (s ^ 2) (sigma 1 (s ^ 2)) = 1 := by
    have hcop : Nat.Coprime s (sigma 1 (s ^ 2)) := by
      change Nat.gcd s (sigma 1 (s ^ 2)) = 1
      exact (congrArg (fun t => Nat.gcd t (sigma 1 (s ^ 2))) hsx).trans (cop.pow_left e).gcd_eq_one
    exact (hcop.pow_left 2).gcd_eq_one
  rw [gcd, hg, add_assoc] at ht
  have dq : q ∣ 2 := by
    apply (Nat.dvd_add_iff_right (dvd_mul_right q z)).mpr
    change q ∣ q * z + (1 + 1)
    rw [ht]
    exact dvd_mul_of_dvd_right (hd.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _
  have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp dq
  have ho := Nat.odd_iff.mp (hs.of_dvd_nat hd)
  omega

