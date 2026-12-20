import OMAReductions.R_mo_412500_R1

/-!
# Splitting the square part into two coprime squares

Vlad Matei's comment on MathOverflow 412500 observes that a coprime pair
of divisor sums forces the Euler factor's divisor sum to be twice a square.
We keep track of the complementary square as well. For longer exponents
an odd geometric sum must itself be square. For exponent one we obtain
two coupled divisor-sum equations with a common positive multiplier.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_mo_412500_R1_H2_R1

open Finset
open OMA.S_mo_412500 (sigma)

theorem sigma_pow {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    sigma (p ^ k) = ∑ i ∈ range (k + 1), p ^ i := by
  unfold sigma
  exact Nat.sum_divisors_prime_pow (f := fun x => x) hp

theorem sigma_strict {n : ℕ} (hn : 1 < n) : n < sigma n := by
  unfold sigma
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h : 1 ≤ ∑ d ∈ n.properDivisors, d :=
    single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
  omega

theorem square_factor {a b c : ℕ} (hc : Nat.Coprime a b) (h : a * b = c ^ 2) :
    ∃ d, a = d ^ 2 := by
  have hu : IsUnit (Nat.gcd a b) := by rw [hc.gcd_eq_one]; exact isUnit_one
  exact exists_eq_pow_of_mul_eq_pow hu h

theorem geometric_mod_two {p : ℕ} (hp : p % 4 = 1) (k : ℕ) :
    (∑ i ∈ range k, p ^ i) % 2 = k % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_mod, Nat.pow_mod, show p % 2 = 1 by omega, one_pow, ih]
    omega

theorem prime_coprime_sigma_pow {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    Nat.Coprime (p ^ k) (sigma (p ^ k)) := by
  apply Nat.Coprime.pow_left
  rw [sigma_pow hp, sum_range_succ']
  simp only [pow_succ', ← mul_sum, pow_zero]
  exact (Nat.coprime_mul_left_add_right p 1 _).mpr (Nat.coprime_one_right _)

/-- Once the Euler factor supplies the two, the two remaining parts of a square
must be coprime squares themselves. -/
theorem split_square {p k a : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1)
    (hk4 : k % 4 = 1) (ha : Nat.Coprime p a)
    (he : sigma (p ^ k * a ^ 2) = 2 * (p ^ k * a ^ 2))
    (hc : Nat.Coprime (sigma (p ^ k)) (sigma (a ^ 2))) :
    ∃ u v : ℕ, a ^ 2 = u ^ 2 * v ^ 2 ∧ Nat.Coprime (u ^ 2) (v ^ 2) ∧
      sigma (p ^ k) = 2 * u ^ 2 ∧ sigma (u ^ 2) * sigma (v ^ 2) = p ^ k * v ^ 2 := by
  have heven : 2 ∣ sigma (p ^ k) := by
    rw [sigma_pow hp, Nat.dvd_iff_mod_eq_zero, geometric_mod_two hp4]
    omega
  obtain ⟨A, hA⟩ := heven
  have hm : sigma (p ^ k) * sigma (a ^ 2) = 2 * (p ^ k * a ^ 2) :=
    ((ha.pow_left k).pow_right 2).sum_divisors_mul.symm.trans he
  rw [hA, mul_assoc] at hm
  have hmul := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hm
  have hpa : Nat.Coprime (p ^ k) A :=
    (prime_coprime_sigma_pow hp k).coprime_dvd_right (by rw [hA]; exact dvd_mul_left _ _)
  have hd : p ^ k ∣ sigma (a ^ 2) :=
    hpa.dvd_of_dvd_mul_left (hmul.symm ▸ dvd_mul_right (p ^ k) (a ^ 2))
  obtain ⟨B, hB⟩ := hd
  have hAB : A * B = a ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k)
    rw [mul_left_comm, ← hB, hmul]
  have cop : Nat.Coprime A B :=
    (hc.coprime_dvd_left (by rw [hA]; exact dvd_mul_left _ _ : A ∣ sigma (p ^ k))).coprime_dvd_right
      (by rw [hB]; exact dvd_mul_left _ _)
  obtain ⟨u, rfl⟩ := square_factor cop hAB
  obtain ⟨v, rfl⟩ := square_factor cop.symm ((mul_comm _ _).trans hAB)
  refine ⟨u, v, hAB.symm, cop, hA, ?_⟩
  have hs : sigma (u ^ 2 * v ^ 2) = sigma (u ^ 2) * sigma (v ^ 2) :=
    cop.sum_divisors_mul
  rw [← hs, hAB, hB]

/-- The odd half of the geometric sum separates from its even cofactor. -/
theorem half_square {p k h u : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1)
    (hh : k + 1 = h + h) (ho : h % 2 = 1) (hs : sigma (p ^ k) = 2 * u ^ 2) :
    ∃ w : ℕ, (∑ i ∈ range h, p ^ i) = w ^ 2 := by
  let S := ∑ i ∈ range h, p ^ i
  have hodd : Nat.Coprime S 2 := by
    rw [Nat.coprime_two_right, Nat.odd_iff]
    exact (geometric_mod_two hp4 h).trans ho
  have hgeom : S * (p - 1) + 1 = p ^ h := by
    have ht := geom_sum_mul_of_one_le hp.one_le h
    change S * (p - 1) = p ^ h - 1 at ht
    rw [ht, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)]
  have hcop : Nat.Coprime S (p ^ h + 1) := by
    rw [← hgeom, add_assoc]
    exact (Nat.coprime_mul_left_add_right S 2 _).mpr hodd
  have heven : 2 ∣ p ^ h + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, show p % 2 = 1 by omega, one_pow]
    decide
  obtain ⟨b, hb⟩ := heven
  have heq : S * (p ^ h + 1) = 2 * u ^ 2 := by
    rw [← hs, sigma_pow hp, hh, sum_range_add]
    simp only [pow_add, ← mul_sum, S]
    ring
  have hprod : S * b = u ^ 2 := by
    rw [hb, mul_left_comm] at heq
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) heq
  exact square_factor (hcop.coprime_dvd_right (by rw [hb]; exact dvd_mul_left _ _)) hprod

/-- The restricted square-repunit exclusion from Ljunggren's theorem.
Both exceptional bases from that theorem are 3 modulo 4. -/
def H1 : Prop := ∀ (p h w : ℕ), Nat.Prime p → p % 4 = 1 → 1 < h → h % 2 = 1 →
    (∑ i ∈ range h, p ^ i) ≠ w ^ 2

/-- The remaining arithmetic obstruction for exponent one. The common multiplier
exhibits a divisibility condition on each of the two complementary squares. -/
def H2 : Prop := ∀ (p u v t : ℕ), Nat.Prime p → p % 16 = 1 →
    1 < u → 1 < v → 0 < t → Odd u → Odd v →
    Nat.Coprime (u ^ 2) (v ^ 2) → Nat.Coprime p v →
    p + 1 = 2 * u ^ 2 → sigma (u ^ 2) * t = v ^ 2 → sigma (v ^ 2) ≠ p * t

/-- A prime divisor sum of an odd integer cannot reach the almost-perfect threshold. -/
def H3 : Prop := ∀ n : ℕ, 1 < n → Odd n → Nat.Prime (sigma n) → sigma n < 2 * n - 1

theorem residue_sixteen {p u : ℕ} (ho : Odd u) (h : p + 1 = 2 * u ^ 2) :
    p % 16 = 1 := by
  have hmod : u ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have hod := Nat.odd_iff.mp ho
    have hu : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
    rcases hu with h1 | h1 | h1 | h1 <;> rw [h1]
  omega

/-- A nontrivial complementary square forces the prime onto its divisor sum. -/
theorem exponent_one (h2 : H2) (h3 : H3) {p u v : ℕ} (hp : Nat.Prime p)
    (hu : Odd u) (hv : Odd v) (hc : Nat.Coprime (u ^ 2) (v ^ 2))
    (hpv : Nat.Coprime p v) (he : p + 1 = 2 * u ^ 2)
    (hs : sigma (u ^ 2) * sigma (v ^ 2) = p * v ^ 2) : False := by
  have hp2 := hp.two_le
  have hu2 : 1 < u ^ 2 := by omega
  have hu1 : 1 < u := by
    by_contra! h
    exact (not_le.mpr hu2) (by simpa using Nat.pow_le_pow_left h 2)
  have hv0 := Nat.odd_iff.mp hv
  by_cases hv1 : v = 1
  · have hsig : sigma (u ^ 2) = p := by
      simpa only [hv1, one_pow, show sigma 1 = 1 by decide, mul_one] using hs
    have hlt := h3 (u ^ 2) hu2 hu.pow (hsig.symm ▸ hp)
    omega
  have hgt := sigma_strict (show 1 < v ^ 2 from one_lt_pow₀ (by omega) (by decide))
  have hlt : sigma (u ^ 2) < p := by
    by_contra! h
    exact (Nat.mul_lt_mul_of_pos_left hgt hp.pos).not_ge
      ((Nat.mul_le_mul_right _ h).trans hs.le)
  have hd : p ∣ sigma (v ^ 2) := by
    have hdprod : p ∣ sigma (u ^ 2) * sigma (v ^ 2) := by rw [hs]; exact dvd_mul_right _ _
    exact (hp.dvd_mul.mp hdprod).resolve_left fun hd =>
      hlt.not_ge (Nat.le_of_dvd (lt_trans (by omega) (sigma_strict hu2)) hd)
  obtain ⟨t, ht⟩ := hd
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by intro heq; rw [heq, mul_zero] at ht; omega)
  have ht' : sigma (u ^ 2) * t = v ^ 2 := by
    rw [ht, mul_left_comm] at hs
    exact Nat.eq_of_mul_eq_mul_left hp.pos hs
  exact h2 p u v t hp (residue_sixteen hu he) hu1 (by omega) ht0 hu hv hc hpv he ht' ht

/-- The splitting needs neither the linked-count inequality nor a lower
bound on the number of distinct prime factors. -/
theorem for_square (h1 : H1) (h2 : H2) (h3 : H3) {p k a : ℕ}
    (hp : Nat.Prime p) (hp4 : p % 4 = 1) (hk4 : k % 4 = 1)
    (ha : Nat.Coprime p a) (ho : Odd a)
    (he : sigma (p ^ k * a ^ 2) = 2 * (p ^ k * a ^ 2)) :
    1 < Nat.gcd (sigma (p ^ k)) (sigma (a ^ 2)) := by
  by_contra! h
  have hpos : 0 < sigma (p ^ k) :=
    lt_trans (pow_pos hp.pos k) (sigma_strict (one_lt_pow₀ hp.one_lt (by omega)))
  have hpG := Nat.gcd_pos_of_pos_left (sigma (a ^ 2)) hpos
  have hc : Nat.Coprime (sigma (p ^ k)) (sigma (a ^ 2)) := by
    unfold Nat.Coprime
    omega
  obtain ⟨u, v, huv, hcop, hs, hs'⟩ := split_square hp hp4 hk4 ha he hc
  by_cases hk : k = 1
  · subst k
    rw [sigma_pow hp] at hs
    have heq : p + 1 = 2 * u ^ 2 := by
      simpa only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one,
        add_comm 1 p] using hs
    rw [pow_one] at hs'
    have hodd : Nat.Coprime 2 (u ^ 2 * v ^ 2) := by
      rw [← huv]
      exact ho.coprime_two_left.pow_right 2
    have hu : u ∣ u ^ 2 * v ^ 2 := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
    have hv : v ∣ u ^ 2 * v ^ 2 := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
    have hpv : Nat.Coprime p v :=
      (ha.pow_right 2).coprime_dvd_right (by rwa [huv])
    exact exponent_one h2 h3 hp (hodd.coprime_dvd_right hu).odd_of_left
      (hodd.coprime_dvd_right hv).odd_of_left hcop hpv heq hs'
  · let r := (k + 1) / 2
    have hr : k + 1 = r + r := by dsimp only [r]; omega
    have hor : r % 2 = 1 := by omega
    obtain ⟨w, hw⟩ := half_square hp hp4 hr hor hs
    exact h1 p r w hp hp4 (by omega) hor hw

theorem main : H1 → H2 → H3 → OMA.R_mo_412500_R1.H2 := by
  intro h1 h2 h3 v p k prime exponent _ hp hp4 hk4 _ hpr
  dsimp only
  intro hperfect _
  -- The product rewrite follows the parent reduction by bigdegenenergy.
  let a := ∏ i : Fin v, prime i ^ exponent i
  have hsq : (∏ i : Fin v, prime i ^ (2 * exponent i)) = a ^ 2 := by
    dsimp only [a]
    rw [← prod_pow]
    apply prod_congr rfl
    intro i _
    rw [← pow_mul, Nat.mul_comm 2]
  have hc : Nat.Coprime p a := by
    apply Nat.Coprime.prod_right
    intro i _
    exact ((Nat.coprime_primes hp (hpr i).1).mpr (Ne.symm (hpr i).2.2.1)).pow_right _
  have ho : Nat.Coprime 2 a := by
    apply Nat.Coprime.prod_right
    intro i _
    exact (hpr i).2.1.coprime_two_left.pow_right _
  rw [hsq] at hperfect ⊢
  exact for_square h1 h2 h3 hp hp4 hk4 hc ho.odd_of_left hperfect

end OMA.R_mo_412500_R1_H2_R1
