import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1
import Mathlib

/-!
# Removing the largest prime power from the almost perfect equation

For any coprime split d*n of the odd part, put A = t*d,
C = (t-1)*σ(d), D = A-C, where t is the next power of two.
The remaining primes satisfy bounds in terms of the prefix d.
When n is a power of the largest prime, d alone determines both
that prime and its entire power by two integer divisions.
-/
-- Credit: @ihor-sokoliuk

open Finset
open scoped ArithmeticFunction.sigma

namespace OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H2_R2

/-- Exclude the remaining candidates, indexed only by the exponent of two and
the smaller coprime factor. The putative largest prime and its power are computed. -/
def H1 : Prop :=
  ∀ a d : ℕ, 2 ≤ a → 1 < d →
    let t := 2 ^ (a + 1)
    let A := t * d
    let C := (t - 1) * σ 1 d
    let D := A - C
    let q := A / D
    let n := (C + 1 - q) / (A - D * q)
    let m := d * n
    1 < D → D * q < A → q.Prime → (∀ p ∈ d.primeFactors, p < q) →
    (∃ k : ℕ, 0 < k ∧ n = q ^ k) → d.Coprime n → Odd m → IsSquare m →
    (∀ b u : ℕ, m = b * u → b.Coprime u → 1 < u →
      let X := t * b
      let Y := (t - 1) * σ 1 b
      let Z := X - Y
      let r := u.primeFactors.card
      0 < Z ∧ (∀ p ∈ u.primeFactors, Y < Z * p) ∧
      Z * u.minFac ≤ r * X ∧ Z * u.minFac * u + r * (Y + 1) ≤ u.minFac + r * X * u) →
    (A - D * q) * n + q ≠ C + 1

/-- Every proper divisor can be enlarged by at least one prime factor.
The images for each prime omit the divisor one. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n →
    n.minFac * (σ 1 n - n) ≤ n.primeFactors.card * (σ 1 n - 1)

theorem deficiency {A C n : ℕ} (eq : 1 + C * σ 1 n = A * n) :
    C < A ∧ (A - C) * n = 1 + C * (σ 1 n - n) := by
  have le : n ≤ σ 1 n := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have lt : C < A := by
    by_contra! h
    have := Nat.mul_le_mul h le
    omega
  rw [Nat.sub_mul, Nat.mul_sub]
  have := Nat.mul_le_mul_left C le
  omega

theorem split_equation {t m : ℕ} (eq : 1 + (t - 1) * σ 1 m = t * m)
    {b u : ℕ} (fac : m = b * u) (co : b.Coprime u) :
    1 + ((t - 1) * σ 1 b) * σ 1 u = t * b * u := by
  rw [fac, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co] at eq
  simpa only [mul_assoc] using eq

theorem lower {A C n : ℕ} (hn : 1 < n) (eq : 1 + C * σ 1 n = A * n) :
    ∀ p ∈ n.primeFactors, C < (A - C) * p := by
  intro p h
  have hp := Nat.mem_primeFactors.mp h
  have pd : n / p ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hp.2.1, Nat.div_lt_self (by omega) hp.1.one_lt⟩
  have le : n / p ≤ σ 1 n - n := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
      Nat.add_sub_cancel]
    exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) pd
  by_contra! bad
  have hmul := Nat.mul_le_mul bad le
  rw [mul_assoc, Nat.mul_div_cancel' hp.2.1] at hmul
  have := (deficiency eq).2
  omega

/-- Bounds for every unpeeled cofactor, irrespective of the order of splitting. -/
theorem recursive_bounds (cover : H2) (t m : ℕ) (eq : 1 + (t - 1) * σ 1 m = t * m) :
    ∀ b u : ℕ, m = b * u → b.Coprime u → 1 < u →
      let X := t * b
      let Y := (t - 1) * σ 1 b
      let Z := X - Y
      let r := u.primeFactors.card
      0 < Z ∧ (∀ p ∈ u.primeFactors, Y < Z * p) ∧
      Z * u.minFac ≤ r * X ∧ Z * u.minFac * u + r * (Y + 1) ≤ u.minFac + r * X * u := by
  intro b u fac co hu X Y Z r
  have h : 1 + Y * σ 1 u = X * u := split_equation eq fac co
  have ht : Y < X := (deficiency h).1
  have hd : Z * u = 1 + Y * (σ 1 u - u) := (deficiency h).2
  have us : u ≤ σ 1 u := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have cap : Y * (σ 1 u - 1) + (Y + 1) = X * u := by
    rw [Nat.mul_sub, mul_one]
    have le : Y ≤ Y * σ 1 u := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have sharp : Z * u.minFac * u + r * (Y + 1) ≤ u.minFac + r * X * u := by
    calc
      _ = u.minFac + Y * (u.minFac * (σ 1 u - u)) + r * (Y + 1) := by
        rw [mul_right_comm Z u.minFac, hd]
        ring
      _ ≤ u.minFac + Y * (r * (σ 1 u - 1)) + r * (Y + 1) :=
        by gcongr u.minFac + Y * ?_ + r * (Y + 1); exact cover u hu
      _ = u.minFac + r * (Y * (σ 1 u - 1) + (Y + 1)) := by ring
      _ = _ := by rw [cap, mul_assoc r X u]
  refine ⟨Nat.sub_pos_of_lt ht, lower hu h, ?_, sharp⟩
  have hr : 0 < r := card_pos.mpr ⟨u.minFac, Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime hu.ne', Nat.minFac_dvd _, by omega⟩⟩
  have pos : 0 < r * (Y + 1) := by positivity
  have small : u.minFac ≤ u := Nat.le_of_dvd (by omega) (Nat.minFac_dvd _)
  by_contra! bad
  have hw := Nat.mul_le_mul_right u (show r * X + 1 ≤ Z * u.minFac from bad)
  rw [Nat.add_mul, one_mul] at hw
  omega

theorem prime_power_sums {q : ℕ} (prime : q.Prime) (k : ℕ) :
    σ 1 (q ^ k) = (∑ i ∈ range k, q ^ i) + q ^ k ∧
    σ 1 (q ^ k) = 1 + q * (∑ i ∈ range k, q ^ i) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow prime]
  refine ⟨sum_range_succ _ _, ?_⟩
  rw [sum_range_succ', mul_sum]
  simp only [pow_succ', pow_zero, add_comm]

/-- A terminal prime power is determined by A and C. -/
theorem terminal {A C q k : ℕ} (prime : q.Prime) (hk : 0 < k) (neq : q ≠ A)
    (eq : 1 + C * σ 1 (q ^ k) = A * q ^ k) :
    let D := A - C
    1 < D ∧ D * q < A ∧ A / D = q ∧
      (C + 1 - q) / (A - D * q) = q ^ k ∧ (A - D * q) * q ^ k + q = C + 1 := by
  intro D
  let s := ∑ i ∈ range k, q ^ i
  have hs : 1 ≤ s := by
    have h := single_le_sum (f := fun i => q ^ i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hk)
    simpa [s] using h
  have ac := (deficiency eq).1
  have Dpos : 0 < D := Nat.sub_pos_of_lt ac
  have CD : C + D = A := Nat.add_sub_of_le ac.le
  have h₁ : σ 1 (q ^ k) = s + q ^ k := (prime_power_sums prime k).1
  have h₂ : σ 1 (q ^ k) = 1 + q * s := (prime_power_sums prime k).2
  have h₃ : D * q ^ k = 1 + C * s := by
    have h := (deficiency eq).2
    rw [h₁, Nat.add_sub_cancel] at h
    exact h
  have key : A * s + 1 = D * q * s + D := by
    nlinarith only [congrArg (fun x => x * s) CD,
      congrArg (fun x => D * x) (h₁.symm.trans h₂), h₃]
  have bigger : 1 < D := by
    by_contra! h
    rw [show D = 1 by omega, one_mul] at key
    exact neq (Nat.eq_of_mul_eq_mul_right hs (by omega))
  have lt : D * q < A := by
    by_contra! ge
    have := Nat.mul_le_mul_right s ge
    omega
  have rem : A - D * q < D := by
    have h := Nat.le_mul_of_pos_right (A - D * q) hs
    rw [Nat.sub_mul A (D * q) s] at h
    omega
  have division : A / D = q := by
    apply Nat.le_antisymm
    · apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul Dpos).mpr
      rw [Nat.succ_mul, mul_comm q D]
      omega
    · exact (Nat.le_div_iff_mul_le Dpos).mpr (by rw [mul_comm]; exact lt.le)
  have tailEq : (A - D * q) * q ^ k + q = C + 1 := by
    have raw : A * q ^ k + q = C + 1 + D * q * q ^ k := by
      rw [← eq, h₂, mul_right_comm D q, h₃]
      ring
    have le := Nat.mul_le_mul_right (q ^ k) lt.le
    rw [Nat.sub_mul A (D * q)]
    omega
  refine ⟨bigger, lt, division, ?_, tailEq⟩
  rw [show C + 1 - q = (A - D * q) * q ^ k by omega]
  exact Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt lt)

/-- The final divisibility test already recovers the original equation. -/
theorem converse (no : OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1.H2) :
    H1 := by
  intro a d ha big t A C D q n m hd lt hq _ power co odd sq _ tailEq
  obtain ⟨k, _, nk⟩ := power
  have small : C < A := by unfold D at hd; omega
  have CD : C + D = A := Nat.add_sub_of_le small.le
  have eqn : A * n = 1 + C * σ 1 n := by
    have h := (prime_power_sums hq k)
    rw [← nk] at h
    obtain ⟨h₁, h₂⟩ := h
    have dif : A * n + q = C + 1 + D * q * n := by
      rw [Nat.sub_mul] at tailEq
      have hh := Nat.mul_le_mul_right n lt.le
      omega
    have eq : q * (A * n) + (1 + C * σ 1 n) = A * n + q * (1 + C * σ 1 n) := by
      nlinarith only [dif, congrArg (fun x => x * q * n) CD,
        congrArg (fun x => C * q * x) h₁, congrArg (fun x => C * x) h₂]
    rcases lt_trichotomy (A * n) (1 + C * σ 1 n) with h | h | h
    · nlinarith only [eq, hq.one_lt, h]
    · exact h
    · nlinarith only [eq, hq.one_lt, h]
  apply no a m ha odd (by
    have hn : 1 ≤ n := by rw [nk]; exact Nat.one_le_pow _ _ hq.pos
    unfold m
    exact lt_of_lt_of_le (big : 1 < d) (Nat.le_mul_of_pos_right _ hn)) sq
  unfold m
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co]
  change 1 + (t - 1) * (σ 1 d * σ 1 n) = _
  rw [← mul_assoc (t - 1)]
  change 1 + C * σ 1 n = _
  rw [← eqn]
  unfold A t
  rw [pow_succ]
  ring

theorem main : H1 → H2 →
    OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1.H2 := by
  intro exclude cover a m ha odd hm sq original
  let t := 2 ^ (a + 1)
  have eq : 1 + (t - 1) * σ 1 m = t * m := by
    unfold t
    rw [original, pow_succ]
    ring
  have nz : m ≠ 0 := by omega
  obtain ⟨p, hp, pd⟩ := Nat.exists_prime_and_dvd hm.ne'
  have nonempty : m.primeFactors.Nonempty := ⟨p, Nat.mem_primeFactors.mpr ⟨hp, pd, nz⟩⟩
  let q := m.primeFactors.max' nonempty
  have hq := Nat.mem_primeFactors.mp (max'_mem m.primeFactors nonempty)
  let k := m.factorization q
  let d := m / q ^ k
  have prime : q.Prime := hq.1
  have hk : 0 < k := prime.factorization_pos_of_dvd nz hq.2.1
  have fac : m = d * q ^ k := by
    rw [mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self m q).symm
  have co : d.Coprime (q ^ k) := (Nat.coprime_ordCompl prime nz).symm.pow_right k
  have maxq (r : ℕ) (hr : r ∈ d.primeFactors) : r < q := by
    obtain ⟨rp, rd, _⟩ := Nat.mem_primeFactors.mp hr
    have rm := rd.trans (show d ∣ m from ⟨_, fac⟩)
    have le : r ≤ q := le_max' _ _ (Nat.mem_primeFactors.mpr ⟨rp, rm, nz⟩)
    exact lt_of_le_of_ne le (fun he => Nat.not_dvd_ordCompl prime nz (show q ∣ d by rw [← he]; exact rd))
  let A := t * d
  let C := (t - 1) * σ 1 d
  let D := A - C
  have neq : q ≠ A := by
    have two : 2 ∣ A := by unfold A t; rw [pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    intro e
    have dvd : 2 ∣ m := (show 2 ∣ q by rw [e]; exact two).trans hq.2.1
    have := Nat.odd_iff.mp odd
    omega
  obtain ⟨hd, lt, quot, pow, tailEq⟩ := terminal prime hk neq (split_equation eq fac co)
  have big : 1 < d := by
    have dp : 0 < d := Nat.ordCompl_pos q nz
    by_contra! h
    change 1 < t * d - (t - 1) * σ 1 d at hd
    rw [show d = 1 by omega, ArithmeticFunction.sigma_one, mul_one, mul_one] at hd
    omega
  have test := exclude a d ha big
  dsimp only at test
  rw [quot, pow, ← fac] at test
  exact test hd lt prime maxq ⟨k, hk, rfl⟩ co odd sq (recursive_bounds cover t m eq) tailEq

end OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H2_R2

