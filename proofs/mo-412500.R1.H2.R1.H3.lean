import OMAReductions.R_mo_412500_R1_H2_R1

/-!
# A prime divisor sum of an odd integer is below twice the input minus one

Choose a prime-power component. Its divisor sum is a nontrivial divisor of
the prime total, so it must equal that total. The geometric identity and
the lower bound three on the base then give a strict estimate.
-/
-- Credit: @ihor-sokoliuk

open OMA.S_mo_412500 (sigma)
open OMA.R_mo_412500_R1_H2_R1

theorem OMA.solution : OMA.R_mo_412500_R1_H2_R1.H3 := by
  intro n hn ho hp
  obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hq2 := hq.two_le
  have hq3 : 3 ≤ q := by
    have hodd := Nat.odd_iff.mp (ho.coprime_two_left.coprime_dvd_right hqn).odd_of_left
    omega
  let e := n.factorization q
  have hn0 : n ≠ 0 := by omega
  have he : 0 < e := hq.factorization_pos_of_dvd hn0 hqn
  have hlt := sigma_strict (show 1 < q ^ e from one_lt_pow₀ hq.one_lt he.ne')
  have hdiv : sigma (q ^ e) ∣ sigma n := by
    refine ⟨sigma (n / q ^ e), ?_⟩
    have hprod : sigma (q ^ e * (n / q ^ e)) = sigma (q ^ e) * sigma (n / q ^ e) :=
      ((Nat.coprime_ordCompl hq hn0).pow_left e).sum_divisors_mul
    exact (congrArg sigma (Nat.ordProj_mul_ordCompl_eq_self n q)).symm.trans hprod
  have hqpos := pow_pos hq.pos e
  have hsum : sigma (q ^ e) = sigma n :=
    (hp.eq_one_or_self_of_dvd _ hdiv).resolve_left (by omega)
  have hgeom : sigma n * (q - 1) + 1 = q ^ e * q := by
    rw [← hsum, sigma_pow hq, geom_sum_mul_of_one_le hq.one_le, pow_succ]
    exact Nat.sub_add_cancel (Nat.mul_pos hqpos hq.pos)
  have hu : sigma n * (q - 1) + 1 ≤ n * q :=
    hgeom.le.trans (Nat.mul_le_mul_right _ (Nat.ordProj_le q hn0))
  have hv : n * q < (2 * n - 1) * (q - 1) + 1 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hq3
    rw [show 2 * (2 + a) - 1 = 3 + 2 * a by omega, show 3 + b - 1 = 2 + b by omega]
    nlinarith
  by_contra! h
  exact (hu.trans_lt hv).not_ge (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)
