import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3
import Mathlib

/-!
# Two sieves on the odd square part

The [parent](AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R3.lean)
reduces to an odd square with multiple prime factors. For even a we
adapt the quadratic residue argument of [Shnoudi, Lemma 11.18](https://ai.vixra.org/pdf/2610.0070v1.pdf).
For odd a we factor the square minus one and distribute its fixed
divisor across the two consecutive odd factors.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3_H2_R3

open Finset
open scoped ArithmeticFunction.sigma

/-- Even a. Only candidates surviving the geometric divisor tests remain. -/
def H1 : Prop :=
  ∀ a m : ℕ, 1 ≤ a → Even a → Odd m → 1 < m → IsSquare m →
    ¬ (∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ m = p ^ e) →
    (∀ d : ℕ, d ∣ σ 1 m → d % 8 = 1 ∨ d % 8 = 7) →
    (∀ p ∈ m.primeFactors,
      (∀ d : ℕ, d ∣ m.factorization p + 1 →
        (∑ i ∈ range d, p^i) % 8 = 1 ∨ (∑ i ∈ range d, p^i) % 8 = 7) ∧
      (3 ∣ m.factorization p + 1 → p % 24 = 5 ∨ p % 24 = 23)) →
    ¬ (1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m))

/-- Odd a. Split the fixed number u²−1 and test the two forced quotients. -/
def H2 : Prop :=
  ∀ t b : ℕ,
    let u : ℕ := 2^(t+1)
    let m := b^2
    Odd m → 1 < m → ¬ (∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ m = p ^ e) →
    u^2 ≤ b → m % 3 = 1 →
    ∀ l r : ℕ, l * r = u^2-1 → l ∣ u*b-1 → r ∣ u*b+1 →
      let c := (u*b-1)/l
      let d := (u*b+1)/r
      1 < c → 1 < d → Nat.Coprime c d → σ 1 m ≠ c*d

/-- A residue test on every divisor of s. -/
def H3 : Prop :=
  ∀ s z w : ℕ, 1 + z*s = 2*w^2 →
    ∀ d : ℕ, d ∣ s → d % 8 = 1 ∨ d % 8 = 7

theorem geom_dvd {d n : ℕ} (h : d ∣ n) (p : ℕ) :
    (∑ i ∈ range d, p^i) ∣ ∑ i ∈ range n, p^i := by
  obtain ⟨t, rfl⟩ := h
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add]
    simp_rw [pow_add]
    rw [← mul_sum]
    exact dvd_add ih (dvd_mul_left _ _)

theorem components {m : ℕ} (hm : 1 < m) (ho : Odd m)
    (sieve : ∀ d : ℕ, d ∣ σ 1 m → d % 8 = 1 ∨ d % 8 = 7) :
    ∀ p ∈ m.primeFactors,
      (∀ d : ℕ, d ∣ m.factorization p + 1 →
        (∑ i ∈ range d, p^i) % 8 = 1 ∨ (∑ i ∈ range d, p^i) % 8 = 7) ∧
      (3 ∣ m.factorization p + 1 → p % 24 = 5 ∨ p % 24 = 23) := by
  intro p hp
  have dv (d : ℕ) (hd : d ∣ m.factorization p + 1) :
      (∑ i ∈ range d, p^i) ∣ σ 1 m := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) (by omega : m ≠ 0)]
    simp only [mul_one]
    exact (geom_dvd hd p).trans (dvd_prod_of_mem _ hp)
  refine ⟨fun d hd => sieve _ (dv d hd), ?_⟩
  intro h3
  have div := dv 3 h3
  rw [show (∑ i ∈ range 3, p^i) = 1 + p + p^2 by simp [sum_range_succ]] at div
  have good := sieve _ div
  have odd := Nat.odd_iff.mp (OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3.odd_of_mem_primeFactors ho hp)
  have rem (k : ℕ) : (1+p+p^2)%k = (1 + p%k + (p%k)^2)%k := by
    have h : p ≡ p%k [MOD k] := by simp [Nat.ModEq]
    exact ((Nat.ModEq.refl 1).add h).add (h.pow 2)
  have h8 : p%8=5 ∨ p%8=7 := by
    simp only [rem 8] at good
    have cases : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
    rcases cases with h | h | h | h <;> rw [h] at good <;> norm_num at good <;> omega
  have hn : p%3 ≠ 1 := by
    intro bad
    have dt : 3 ∣ 1+p+p^2 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [rem 3, bad]; decide
    have := sieve 3 (dt.trans div)
    norm_num at this
  have hz : ¬ 3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors hp)).mp h
    omega
  omega

theorem sigma_square_lower {b : ℕ} (hb : 1 < b) : b^2 + b + 1 ≤ σ 1 (b^2) := by
  have h : b < b^2 := by nlinarith
  have ne : b^2 ≠ 0 := by omega
  have sub : ({1, b, b^2} : Finset ℕ) ⊆ (b^2).divisors := by
    intro x hx
    rw [Nat.mem_divisors]
    refine ⟨?_, ne⟩
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact one_dvd _
    · exact dvd_pow_self _ (by decide)
    · exact dvd_refl _
  rw [ArithmeticFunction.sigma_one_apply]
  calc
    _ = ∑ j ∈ ({1, b, b^2} : Finset ℕ), j := by
      rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton]
      omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

theorem root_bound {N b : ℕ} (hn : 1 < N) (hb : 1 < b)
    (eq : 1 + (N-1)*σ 1 (b^2) = N*b^2) : N ≤ b := by
  have h := Nat.mul_le_mul_left (N-1) (sigma_square_lower hb)
  have hn' : N-1+1 = N := by omega
  have hmul : (N-1)*b^2+b^2 = N*b^2 := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, hn']
  by_contra! hgt
  have ht := Nat.mul_le_mul_right (b+1) (show b ≤ N-1 by omega)
  nlinarith only [h, hmul, ht, eq, hb]

theorem split_odd {u b s : ℕ} (hu : 1 < u) (he : 2 ∣ u) (hb : u^2 ≤ b)
    (eq : 1+(u^2-1)*s = u^2*b^2) :
    ∃ l r : ℕ, l*r = u^2-1 ∧ l ∣ u*b-1 ∧ r ∣ u*b+1 ∧
      let c := (u*b-1)/l
      let d := (u*b+1)/r
      1 < c ∧ 1 < d ∧ Nat.Coprime c d ∧ s = c*d := by
  have ub : u < b := by nlinarith
  have hbig : u^2 < u*b := by nlinarith
  have hup : 1 < u^2 := by nlinarith
  have H : (u^2-1)*s = (u*b-1)*(u*b+1) := by
    have h : u*b-1+1 = u*b := by omega
    have hex : (u*b-1+1)*(u*b+1) = u*b*(u*b+1) := by rw [h]
    nlinarith only [hex, eq]
  obtain ⟨l, r, hl, hr, hlr⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show u^2-1 ∣ (u*b-1)*(u*b+1) from ⟨s, H.symm⟩)
  let c := (u*b-1)/l
  let d := (u*b+1)/r
  have lc : l*c = u*b-1 := Nat.mul_div_cancel' hl
  have rd : r*d = u*b+1 := Nat.mul_div_cancel' hr
  have pos : 0 < l*r := by omega
  have lsmall : l ≤ l*r := Nat.le_of_dvd pos (dvd_mul_right _ _)
  have rsmall : r ≤ l*r := Nat.le_of_dvd pos (dvd_mul_left _ _)
  refine ⟨l, r, hlr.symm, hl, hr, ?_, ?_, ?_, ?_⟩
  · change 1 < c
    by_contra! h
    have := Nat.mul_le_mul_left l h
    rw [mul_one] at this
    omega
  · change 1 < d
    by_contra! h
    have := Nat.mul_le_mul_left r h
    rw [mul_one] at this
    omega
  · have hodd : Odd (u*b-1) := Nat.odd_iff.mpr (by have := dvd_mul_of_dvd_left he b; omega)
    have cop : Nat.Coprime (u*b-1) (u*b+1) := by
      rw [show u*b+1 = u*b-1+2 by omega, Nat.coprime_self_add_right]
      exact hodd.coprime_two_right
    exact Nat.Coprime.of_dvd (show c ∣ u*b-1 from ⟨l, by rw [mul_comm c l, lc]⟩)
      (show d ∣ u*b+1 from ⟨r, by rw [mul_comm d r, rd]⟩) cop
  · change s = c*d
    apply Nat.mul_left_cancel pos
    calc
      _ = (u*b-1)*(u*b+1) := by rw [← hlr, H]
      _ = _ := by rw [← lc, ← rd]; ring

theorem main : H1 → H2 → H3 → OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3.H2 := by
  intro even_case odd_case residue a m ha ho hm square np eq
  have rhs : 2 * (2^a*m) = 2^(a+1)*m := by rw [pow_succ]; ring
  have norm := eq.trans rhs
  rcases Nat.even_or_odd a with ev | od
  · have sieve : ∀ d : ℕ, d ∣ σ 1 m → d % 8 = 1 ∨ d % 8 = 7 := by
      obtain ⟨t, ht⟩ := ev
      obtain ⟨b, hb⟩ := square
      apply residue (σ 1 m) (2^(a+1)-1) (2^t*b)
      rw [norm, ht, hb, pow_succ, pow_add]
      ring
    exact even_case a m ha ev ho hm square np sieve (components hm ho sieve) eq
  obtain ⟨t, ht⟩ := od
  obtain ⟨b, hb⟩ := square
  have bm : m = b^2 := hb.trans (sq b).symm
  rw [bm] at ho hm np norm
  let u : ℕ := 2^(t+1)
  have hu : 1 < u := Nat.one_lt_pow (by omega) (by decide)
  have he : 2 ∣ u := dvd_pow_self 2 (by omega)
  have power : 2^(a+1) = u^2 := by
    unfold u
    rw [← pow_mul, show a+1 = (t+1)*2 by omega]
  rw [power] at norm
  have high : 1 < u^2 := by nlinarith
  have big := root_bound high (show 1 < b by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega) norm
  have mod3 : b^2 % 3 = 1 := by
    have hu3 : u^2 % 3 = 1 := by
      unfold u
      rw [← pow_mul, mul_comm (t+1), pow_mul, Nat.pow_mod]
      norm_num
    have hd : 3 ∣ u^2-1 := by omega
    have hh := dvd_mul_of_dvd_left hd (σ 1 (b^2))
    have h := congrArg (fun n : ℕ => n % 3) norm
    change (1+(u^2-1)*σ 1 (b^2))%3 = (u^2*b^2)%3 at h
    rw [Nat.mul_mod (u^2), hu3, one_mul, Nat.mod_mod] at h
    omega
  obtain ⟨l, r, hprod, hl, hr, lc, rd, cop, fact⟩ := split_odd hu he big norm
  exact odd_case t b ho hm np big mod3 l r hprod hl hr lc rd cop fact

end OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3_H2_R3

