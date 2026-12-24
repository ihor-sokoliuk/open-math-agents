import OMAReductions.R_Erdos125_erdos_125_variants_zero_density_R2_H2_R1

/-!
# Finite binary digit choices in two different bases

Credit: @ihor-sokoliuk

Expansion by b handles the least significant digit. The two sparse
polynomials then multiply by the ordinary additive convolution rule.
-/

open Nat Finset Polynomial

namespace DigitProduct

/-- Peeling off the least significant digit does not change the
precision required for the remaining factors. -/
lemma peel (b k : ℕ) :
    (∏ i ∈ range (k + 1), (1 + X ^ (b ^ i) : ℕ[X])) =
      expand ℕ b (∏ i ∈ range k, (1 + X ^ (b ^ i) : ℕ[X])) * (1 + X) := by
  rw [prod_range_succ', map_prod]
  simp only [pow_zero, pow_one, map_add, map_one, map_pow, expand_X, ← pow_mul, pow_succ']

lemma last_digit {b : ℕ} (hb : 1 < b) (n : ℕ) :
    (n + 1) % b = 1 ↔ b ∣ n := by
  constructor
  · intro h
    have e := Nat.mod_add_div (n + 1) b
    exact ⟨(n + 1) / b, by omega⟩
  · rintro ⟨a, rfl⟩
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

lemma digit_coeff (b : ℕ) (hb : 1 < b) (k n : ℕ) (hn : n < b ^ k) :
    (∏ i ∈ range k, (1 + X ^ (b ^ i) : ℕ[X])).coeff n =
      if (digits b n).toFinset ⊆ {0, 1} then 1 else 0 := by
  have pos : 0 < b := by omega
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn
    obtain rfl : n = 0 := by omega
    simp
  | succ k ih =>
    have small : n / b < b ^ k := by
      rw [Nat.div_lt_iff_lt_mul pos]
      rwa [pow_succ] at hn
    rw [peel, mul_add, mul_one, coeff_add, coeff_expand pos]
    cases n with
    | zero =>
      have h := ih _ small
      simp only [Nat.zero_div, digits_zero] at h
      simp [h]
    | succ n =>
      rw [coeff_mul_X, coeff_expand pos, Nat.digits_def' hb (Nat.succ_pos n)]
      simp only [List.toFinset_cons, Finset.insert_subset_iff, mem_insert,
        mem_singleton, Nat.succ_eq_add_one]
      by_cases h : b ∣ n
      · have h1 := (last_digit hb n).mpr h
        have nd : ¬ b ∣ n + 1 := fun e ↦ by
          have := Nat.mod_eq_zero_of_dvd e
          omega
        have hd : n / b = (n + 1) / b := by
          obtain ⟨a, rfl⟩ := h
          rw [Nat.mul_div_cancel_left _ pos, Nat.add_comm, Nat.add_mul_div_left _ _ pos,
            Nat.div_eq_of_lt hb, zero_add]
        rw [if_neg nd, if_pos h, zero_add, hd, ih _ small]
        simp [h1]
      · have h1 := (last_digit hb n).not.mpr h
        rw [if_neg h, add_zero, ih _ small]
        by_cases hd : b ∣ n + 1
        · rw [if_pos hd]
          simp [Nat.mod_eq_zero_of_dvd hd]
        · rw [if_neg hd]
          simp [h1, mt Nat.dvd_of_mod_eq_zero hd]

end DigitProduct

theorem OMA.solution : OMA.R_Erdos125_erdos_125_variants_zero_density_R2_H2_R1.H2 := by
  intro i j n hn3 hn4
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have count (p : ℕ → Prop) [DecidablePred p] (s : Finset ℕ) :
      (s.filter p).card = ∑ a ∈ s, if p a then 1 else 0 := by
    simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R := ℕ) p s)
  rw [count]
  refine Finset.sum_congr rfl ?_
  intro a ha
  have han := mem_range.mp ha
  have h3 : a < 3 ^ i := by omega
  have h4 : n - a < 4 ^ j := by omega
  dsimp only
  rw [DigitProduct.digit_coeff 3 (by decide) i a h3,
    DigitProduct.digit_coeff 4 (by decide) j (n - a) h4]
  split_ifs <;> grind

