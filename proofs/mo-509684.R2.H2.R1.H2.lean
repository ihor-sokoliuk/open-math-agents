import OMAReductions.R_mo_509684_R2_H2_R1

/-!
# Counting prime powers in the proper divisors

On a single prime power the positive exponents give exactly one each.
For coprime products the prime-power divisors form a disjoint union.
Then remove the top divisor precisely when it is itself a prime power.
-/
-- Credit: @ihor-sokoliuk

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_mo_509684_R2_H2_R1.H2 := by
  have full (x : ℕ) : (x.divisors.filter IsPrimePow).card = cardFactors x := by
    refine Nat.recOnPrimeCoprime ?_ ?_ ?_ x
    · simp
    · intro p k hp
      have hs : (∑ i ∈ (p ^ k).divisors, if IsPrimePow i then 1 else 0 : ℕ) = k := by
        rw [Nat.sum_divisors_prime_pow hp, sum_range_succ']
        have hpow (i : ℕ) : IsPrimePow (p ^ (i + 1)) :=
          (isPrimePow_nat_iff _).mpr ⟨p, i + 1, hp, Nat.succ_pos _, rfl⟩
        simp [hpow, not_isPrimePow_one]
      simpa [cardFactors_apply_prime_pow hp] using hs
    · intro a b ha hb hc ia ib
      rw [Nat.mul_divisors_filter_prime_pow hc, filter_union,
        card_union_of_disjoint (Nat.disjoint_divisors_filter_isPrimePow hc), ia, ib,
        cardFactors_mul (by omega) (by omega)]
  intro x
  by_cases hx : x = 0
  · subst x
    simp
  have h := full x
  rw [← Nat.insert_self_properDivisors hx, filter_insert] at h
  have hnot : x ∉ x.properDivisors.filter IsPrimePow :=
    fun he => Nat.self_notMem_properDivisors (mem_filter.mp he).1
  by_cases hp : IsPrimePow x
  · rw [if_pos hp, card_insert_of_notMem hnot] at h
    rw [if_pos hp]
    omega
  · rw [if_neg hp] at h
    simpa [hp] using h

