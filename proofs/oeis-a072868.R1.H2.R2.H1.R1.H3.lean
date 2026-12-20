import OMAReductions.R_oeis_a072868_R1_H2_R2_H1_R1

/-!
# Recovering the dyadic exponent from the odd component

Credit: @ihor-sokoliuk

A divisor d greater than one of U contributes at least U/d to the
proper divisor sum D. Thus every such d exceeds 2^(a+1)−1.
An odd divisor of p+1 now forces 4·2^a < p, leaving a small
remainder T and determining the leading binary digit of S/D.

Uses the imported sigma_scale_lt from
https://github.com/lefttosolve2/open-math-agents/blob/57625fe98df5790b79b16de51efa06368efd4297/reductions/oeis-a072868.R1.H2.R2.lean#L18
-/

namespace OddCore

open ArithmeticFunction

lemma sigma_large {d : ℕ} (hd : 1 < d) : d < sigma 1 d := by
  have one := Finset.single_le_sum (f := fun i : ℕ => i)
    (fun i _ => Nat.zero_le i) (Nat.one_mem_properDivisors_iff_one_lt.mpr hd)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma divisor_lower {U d : ℕ} (hU : 1 < U) (hd : 1 < d) (div : d ∣ U) :
    U ≤ d * (sigma 1 U - U) := by
  obtain ⟨t,rfl⟩ := div
  have ht : 0 < t := by
    by_contra! z
    rw [show t = 0 by omega,mul_zero] at hU
    omega
  have scale : sigma 1 d * t ≤ sigma 1 (d*t) := by
    rcases eq_or_lt_of_le (show 1 ≤ t by omega) with h|h
    · simp [←h]
    · exact (OMA.R_oeis_a072868_R1_H2_R2.sigma_scale_lt (by omega) h).le
  have l := Nat.mul_le_mul_right t (show d+1 ≤ sigma 1 d from sigma_large hd)
  rw [add_mul,one_mul] at l
  exact Nat.mul_le_mul_left _ (by omega)

lemma odd_divisor {p a U : ℕ} (odd : Odd p) (np : ∀ j : ℕ, p+1 ≠ 2^j)
    (div : p+1 ∣ 2^a*U) :
    ∃ d : ℕ, 1 < d ∧ d ∣ U ∧ 2*d ≤ p+1 := by
  obtain ⟨j,d,ds,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show p+1 ≠ 0 by omega)
  have dj : 0 < j := by
    by_contra! z
    rw [show j = 0 by omega,pow_zero,one_mul] at eq
    have := Nat.odd_iff.mp ds
    have := Nat.odd_iff.mp odd
    omega
  have d1 : 1 < d := by
    have neq : d ≠ 1 := by
      intro e
      rw [e,mul_one] at eq
      exact np j eq
    have := Nat.odd_iff.mp ds
    omega
  have dvd : d ∣ p+1 := ⟨2^j,by rw [eq,mul_comm]⟩
  refine ⟨d,d1,(ds.coprime_two_right.pow_right a).dvd_of_dvd_mul_left (dvd.trans div),?_⟩
  rw [eq]
  exact Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) dj)

lemma dyadic {a S D T U p : ℕ} (hd : 0 < D) (sd : S = D+U)
    (bound : 4*2^a < p) (eq : p*T+1 = 2^a*U) (sum : S = 2*2^a*D + T) :
    4*T < U ∧ Nat.log 2 (S/D) = a+1 := by
  have small : 4*T < U := by
    have lt : 2^a*(4*T) < 2^a*U := by
      linarith only [eq,Nat.mul_le_mul_right T bound.le]
    exact (Nat.mul_lt_mul_left (by positivity : 0 < 2^a)).mp lt
  refine ⟨small,Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_⟩
  · rw [Nat.le_div_iff_mul_le hd, pow_succ']
    omega
  · rw [Nat.div_lt_iff_lt_mul hd,pow_succ' _ (a+1),pow_succ' _ a]
    linarith only [sd,small,sum,Nat.zero_le T,Nat.zero_le D]

end OddCore

open ArithmeticFunction in
theorem OMA.solution : OMA.R_oeis_a072868_R1_H2_R2_H1_R1.H3 := by
  intro a U p T hU odd np div ht eq
  let S := sigma 1 U
  let D := S-U
  change S = 2*2^a*D + T → _
  intro sum
  have gt : U < S := OddCore.sigma_large hU
  have hd : 0 < D := Nat.sub_pos_of_lt gt
  have sd : S = D+U := (Nat.sub_add_cancel gt.le).symm
  have large (d : ℕ) (hd1 : 1 < d) (dvd : d ∣ U) : 2*2^a ≤ d := by
    have low : U ≤ d*D := OddCore.divisor_lower hU hd1 dvd
    by_contra! lt
    have le := Nat.mul_le_mul_right D (show d+1 ≤ 2*2^a from lt)
    rw [add_mul,one_mul] at le
    omega
  obtain ⟨d,d1,dvd,le⟩ := OddCore.odd_divisor odd np div
  have high : 4*2^a < p := by
    have := large d d1 dvd
    have oddp := Nat.odd_iff.mp odd
    have ne : p+1 ≠ 4*2^a := by
      intro same
      exact np (a+2) (by rw [same,pow_add]; ring)
    omega
  obtain ⟨small,log⟩ := OddCore.dyadic hd sd high eq sum
  exact ⟨high,small,log,large⟩

