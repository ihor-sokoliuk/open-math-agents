import OMAReductions.R_mo_490214_R1_H1_R1_H3_R1

namespace OMA

open IsLocalRing Finset

/-- In a valuation ring of residue characteristic two, the odd prime
corrections in von Staudt--Clausen already lie in the ring. -/
theorem dyadic_even_bernoulli {K : Type} [Field K] [CharZero K]
    (A : ValuationSubring K) [CharP (ResidueField A) 2] (k : ℕ) (hk : 0 < k) :
    ∃ b : A, (b : K) = algebraMap ℚ K (2 * bernoulli (2*k)) ∧ residue A b = 1 := by
  let S := (range (2*k+2)).filter fun p => Nat.Prime p ∧ p-1 ∣ 2*k
  have h2 : 2 ∈ S := mem_filter.mpr
    ⟨mem_range.mpr (by omega), Nat.prime_two, by simp⟩
  have hinv (p : ℕ) (hp : p ∈ S.erase 2) :
      ∃ a : A, (a : K) = algebraMap ℚ K (1 / (p : ℚ)) := by
    have ho := ((mem_filter.mp (mem_erase.mp hp).2).2.1).odd_of_ne_two (mem_erase.mp hp).1
    have hu : IsUnit (p : A) := by
      rw [← residue_ne_zero_iff_isUnit, map_natCast, CharTwo.natCast_eq_ite,
        if_neg (Nat.not_even_iff_odd.mpr ho)]
      exact one_ne_zero
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    refine ⟨a, ?_⟩
    have he := congrArg A.subtype ha
    rw [map_mul, map_natCast, map_one] at he
    rw [map_div₀, map_one, map_natCast]
    exact (eq_div_iff (by exact_mod_cast (show p ≠ 0 from ho.pos.ne'))).mpr
      (by rw [mul_comm]; exact he)
  choose! a ha using hinv
  obtain ⟨t, ht⟩ := Bernoulli.vonStaudt_clausen k
  change (t : ℚ) = bernoulli (2*k) + ∑ p ∈ S, (1 : ℚ) / p at ht
  rw [← sum_erase_add _ _ h2] at ht
  have hq : 2 * bernoulli (2*k) =
      2 * ((t : ℚ) - ∑ p ∈ S.erase 2, (1 : ℚ) / p) - 1 := by
    rw [ht]
    push_cast
    ring
  refine ⟨2 * ((t : A) - ∑ p ∈ S.erase 2, a p) - 1, ?_, ?_⟩
  · change A.subtype (2 * ((t : A) - ∑ p ∈ S.erase 2, a p) - 1) = _
    rw [hq, map_sub, map_mul, map_sub, map_sum, map_intCast, map_ofNat, map_one]
    simp only [map_sub, map_mul, map_sum, map_intCast, map_ofNat, map_one]
    rw [sum_congr rfl (show ∀ p ∈ S.erase 2, A.subtype (a p) = algebraMap ℚ K (1 / (p : ℚ)) from ha)]
  · rw [map_sub, map_mul, map_ofNat, map_one, CharTwo.two_eq_zero,
      zero_mul, zero_sub, CharTwo.neg_eq]

end OMA

open IsLocalRing

theorem OMA.solution : OMA.R_mo_490214_R1_H1_R1_H3_R1.H1 := by
  let : CharP (ResidueField (PadicAlgCl.valued 2).v.valuationSubring) 2 :=
    OMA.R_mo_490214_R1_H1_R1_H3_R1.residue_char
  exact OMA.dyadic_even_bernoulli _
