import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H2_R2
import Mathlib

/-!
# Cover proper divisors by prime-indexed families
-/
-- Credit: @ihor-sokoliuk

open Finset
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H2_R2.H2 := by
  intro n hn
  have nz : n ≠ 0 := by omega
  let F := fun p : ℕ => n.properDivisors.filter (fun b => p * b ∣ n)
  have cover (b : ℕ) (hb : b ∈ n.properDivisors) :
      ∃ p ∈ n.primeFactors, b ∈ F p := by
    have h := Nat.one_lt_div_of_mem_properDivisors hb
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h.ne'
    have pd : p * b ∣ n := by
      have hb' := Nat.mem_properDivisors.mp hb
      rw [← Nat.div_mul_cancel hb'.1]
      exact Nat.mul_dvd_mul hd (dvd_refl b)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_right _ _).trans pd, nz⟩,
      mem_filter.mpr ⟨hb, pd⟩⟩
  have row (p : ℕ) (hp : p ∈ n.primeFactors) : (∑ b ∈ F p, p * b) ≤ σ 1 n - 1 := by
    have prime := (Nat.mem_primeFactors.mp hp).1
    let g := fun b : ℕ => p * b
    have sub : (F p).image g ⊆ n.divisors.erase 1 := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      have h := mem_filter.mp hb
      have hpos := Nat.pos_of_mem_properDivisors h.1
      have big : 1 < p * b := prime.one_lt.trans_le (Nat.le_mul_of_pos_right _ hpos)
      exact mem_erase.mpr ⟨big.ne', Nat.mem_divisors.mpr ⟨h.2, nz⟩⟩
    have inj : Function.Injective g := fun _ _ h => Nat.eq_of_mul_eq_mul_left prime.pos h
    have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, nz⟩
    calc
      _ = ∑ x ∈ (F p).image g, x := (sum_image inj.injOn).symm
      _ ≤ ∑ x ∈ n.divisors.erase 1, x := sum_le_sum_of_subset sub
      _ = _ := by
        rw [ArithmeticFunction.sigma_one_apply]
        have h := sum_erase_add _ (fun x : ℕ => x) h1
        omega
  have charge (b : ℕ) (hb : b ∈ n.properDivisors) :
      n.minFac * b ≤ ∑ p ∈ n.primeFactors, if p * b ∣ n then p * b else 0 := by
    obtain ⟨p, hp, h⟩ := cover b hb
    have hm := Nat.mem_primeFactors.mp hp
    refine le_trans ?_ (single_le_sum (f := fun r => if r * b ∣ n then r * b else 0)
      (fun _ _ => Nat.zero_le _) hp)
    rw [if_pos (mem_filter.mp h).2]
    exact Nat.mul_le_mul_right b (Nat.minFac_le_of_dvd hm.1.two_le hm.2.1)
  have eq : σ 1 n - n = ∑ b ∈ n.properDivisors, b := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  rw [eq, mul_sum]
  calc
    _ ≤ ∑ b ∈ n.properDivisors, ∑ p ∈ n.primeFactors,
        if p * b ∣ n then p * b else 0 := sum_le_sum charge
    _ = ∑ p ∈ n.primeFactors, ∑ b ∈ F p, p * b := by
      rw [sum_comm]
      simp only [F, sum_filter]
    _ ≤ ∑ _p ∈ n.primeFactors, (σ 1 n - 1) := sum_le_sum row
    _ = _ := by simp

