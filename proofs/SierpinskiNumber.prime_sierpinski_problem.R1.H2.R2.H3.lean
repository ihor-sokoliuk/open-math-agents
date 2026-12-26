import OMAReductions.R_SierpinskiNumber_prime_sierpinski_problem_R1_H2_R2
import Mathlib

/-!
# Proth certificate by the order modulo a least prime factor
-/
-- Credit: @ihor-sokoliuk

theorem OMA.solution : OMA.R_SierpinskiNumber_prime_sierpinski_problem_R1_H2_R2.H3 := by
  intro k n hk hn small N b cert
  have pos : 0 < k * 2 ^ n := by positivity
  have large : 1 < N := Nat.succ_lt_succ pos
  let p := N.minFac
  have prime : p.Prime := Nat.minFac_prime large.ne'
  have dvd : p ∣ N := Nat.minFac_dvd N
  have odd : p ≠ 2 := by
    intro h
    have d : 2 ∣ N := h ▸ dvd
    have even : 2 ∣ k * 2 ^ n := dvd_mul_of_dvd_right (dvd_pow_self _ hn.ne') _
    unfold N at d
    omega
  have : Fact p.Prime := ⟨prime⟩
  have : Fact (2 < p) := ⟨lt_of_le_of_ne prime.two_le (Ne.symm odd)⟩
  let f : ZMod N →+* ZMod p := ZMod.castHom dvd (ZMod p)
  have half : (f b) ^ (2 ^ (n - 1)) = -1 := by
    rw [← map_pow, cert, map_neg, map_one]
  have notone : (f b) ^ (2 ^ (n - 1)) ≠ 1 := by
    rw [half]
    exact ZMod.neg_one_ne_one
  have full : (f b) ^ (2 ^ ((n - 1) + 1)) = 1 := by
    rw [pow_succ, pow_mul, half]
    norm_num
  have nz : f b ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at full
    exact zero_ne_one full
  have order : orderOf (f b) = 2 ^ n := by
    simpa only [Nat.sub_add_cancel hn] using orderOf_eq_prime_pow notone full
  have div : 2 ^ n ∣ p - 1 := by
    rw [← order]
    exact ZMod.orderOf_dvd_card_sub_one nz
  have ple : 2 ^ n ≤ p - 1 := Nat.le_of_dvd (by have := prime.one_lt; omega) div
  have gt : N < p ^ 2 := by
    have main := Nat.mul_lt_mul_of_pos_right small (by positivity : 0 < 2 ^ n)
    have gap : (2 ^ n) ^ 2 < p ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
    rw [pow_two] at gap
    unfold N
    omega
  by_contra composite
  exact gt.not_ge (Nat.minFac_sq_le_self (by omega) composite)

