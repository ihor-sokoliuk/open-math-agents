import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H2_R2
import Mathlib

/-!
# A weighted lower bound for the twin-prime square interval

Deduct only the possible contributions of nonprime prime powers. The only
square in the open interval cannot be a prime power for twins above 3.
The remaining exceptional terms can be charged to distinct odd prime
exponents, each with weight at most log(y)/d.

The finite sieve lemmas below adapt the private results of the parent
reduction Brocard.brocard_conjecture.ferreira_large_n.R2.H2.R2, PR 108609.
The exponent charging approach is inspired by the related upper half
interval result Brocard.prime_of_psi_mass in the R1.H1.R1.H2.R2.H2 proof.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H2_R2_H2_R1

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The remaining analytic estimate, with the full exceptional allowance. -/
def H1 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → (p + 2).Prime →
    let y : ℕ := (p + 2) ^ 2
    ((4 * (p : ℝ) + 3) * (∏ r ∈ Nat.primesLE p, (1 - 1 / (r : ℝ))) / 2) * Real.log y +
      (∑ d ∈ (Icc 3 (Nat.log 2 y)).filter Nat.Prime, Real.log y / (d : ℝ)) ≤
      ∑ n ∈ Ioo (p ^ 2) y, vonMangoldt n

/-- Only one term per odd prime exponent is needed for the nonprime mass. -/
def H2 : Prop :=
  ∀ p : ℕ, 125 ≤ p → p.Prime → (p + 2).Prime →
    let y : ℕ := (p + 2) ^ 2
    (∑ n ∈ (Ioo (p ^ 2) y).filter (fun n => ¬ n.Prime), vonMangoldt n) ≤
      ∑ d ∈ (Icc 3 (Nat.log 2 y)).filter Nat.Prime, Real.log y / (d : ℝ)

theorem multiples_open {x y : ℕ} (hxy : x < y) (d : ℕ) :
    ((Ioo x y).filter fun t => d ∣ t).card = (y - 1) / d - x / d := by
  have sub : ((Ioc 0 x).filter fun t => d ∣ t) ⊆ ((Ioc 0 (y - 1)).filter fun t => d ∣ t) :=
    filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
  have eq : ((Ioo x y).filter fun t => d ∣ t) =
      ((Ioc 0 (y - 1)).filter fun t => d ∣ t) \ ((Ioc 0 x).filter fun t => d ∣ t) := by
    apply Finset.ext
    intro t
    rw [Finset.mem_sdiff]
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ioc]
    omega
  rw [eq, card_sdiff_of_subset sub, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div]

theorem moebius_indicator (g : ℕ) :
    (∑ d ∈ g.divisors, (μ d : ℝ)) = if g = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f g)
    (coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [coe_mul_zeta_apply, intCoe_apply, one_apply] using h

theorem sieve_count {x y P : ℕ} (hxy : x < y) (hP : P ≠ 0) :
    (((Ioo x y).filter fun t => t.Coprime P).card : ℝ) =
      ∑ d ∈ P.divisors, (μ d : ℝ) * (((y - 1) / d - x / d : ℕ) : ℝ) := by
  classical
  have indicator (t : ℕ) : (if t.Coprime P then (1 : ℝ) else 0) =
      ∑ d ∈ P.divisors, if d ∣ t then (μ d : ℝ) else 0 := by
    have hd : (P.divisors.filter fun d => d ∣ t) = (t.gcd P).divisors := by
      rw [← Nat.divisors_filter_dvd_of_dvd hP (Nat.gcd_dvd_right t P)]
      ext d
      simp +contextual [Nat.mem_divisors, Nat.dvd_gcd_iff, hP]
    rw [← sum_filter, hd, moebius_indicator]
  rw [natCast_card_filter]
  simp_rw [indicator]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const, nsmul_eq_mul, multiples_open hxy, mul_comm]

theorem primes_eq_survivors {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (Ioo (p ^ 2) ((p + 2) ^ 2)).filter Nat.Prime =
    (Ioo (p ^ 2) ((p + 2) ^ 2)).filter (fun t => t.Coprime (primorial p)) := by
  apply filter_congr
  intro t ht
  obtain ⟨htl, htu⟩ := mem_Ioo.mp ht
  have hpt : p < t := by nlinarith
  constructor
  · intro htprime
    exact htprime.coprime_iff_not_dvd.mpr fun h => hpt.not_ge (htprime.dvd_primorial_iff.mp h)
  · intro hc
    by_contra hnp
    have hprime := Nat.minFac_prime (n := t) (by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < t) hnp
    have hlt : t.minFac < p + 2 := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle 2
      omega
    have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
    have hle : t.minFac ≤ p := by
      rcases hprime.eq_two_or_odd with h | h <;> omega
    have hg := Nat.dvd_gcd (Nat.minFac_dvd t) (hprime.dvd_primorial_iff.mpr hle)
    rw [hc.gcd_eq_one] at hg
    exact hprime.not_dvd_one hg

/-- Transfer the mass estimate and the exception bound to any requested threshold. -/
theorem mass_to_count {u v : ℕ} (hv : 1 < v) {M E : ℝ}
    (h : M * Real.log v + E ≤ ∑ n ∈ Ioo u v, vonMangoldt n)
    (he : (∑ n ∈ (Ioo u v).filter (fun n => ¬ n.Prime), vonMangoldt n) ≤ E) :
    M ≤ (((Ioo u v).filter Nat.Prime).card : ℝ) := by
  have hv' : (1 : ℝ) < v := by exact_mod_cast hv
  apply le_of_mul_le_mul_right _ (Real.log_pos hv')
  have primeMass : (∑ n ∈ (Ioo u v).filter Nat.Prime, vonMangoldt n) ≤
      (((Ioo u v).filter Nat.Prime).card : ℝ) * Real.log v := by
    calc
      _ ≤ ∑ _n ∈ (Ioo u v).filter Nat.Prime, Real.log v := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hmem, hprime⟩ := mem_filter.mp hn
        rw [vonMangoldt_apply_prime hprime]
        exact Real.log_le_log (by exact_mod_cast hprime.pos)
          (by exact_mod_cast (mem_Ioo.mp hmem).2.le)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [← sum_filter_add_sum_filter_not (Ioo u v) Nat.Prime] at h
  linarith only [h, he, primeMass]

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H2_R2.H2 := by
  intro lower noise
  filter_upwards [lower, eventually_ge_atTop 125] with p hl hlarge
  intro hp hq
  have hcount := mass_to_count (by nlinarith : 1 < (p + 2) ^ 2)
    (hl hp hq) (noise p hlarge hp hq)
  rw [primes_eq_survivors hp (by omega),
    sieve_count (by nlinarith : p ^ 2 < (p + 2) ^ 2) (primorial_ne_zero p)] at hcount
  exact hcount

end OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H2_R2_H2_R1

