import OMAReductions.R_oeis_a373848_R1_H1_R2

/-!
# Inverting the primorial digit product

Credit: @ihor-sokoliuk

The weight of a prime is the product of all primes below it.
Summing valuations against these weights respects multiplication, so
successive prime powers recover the mixed-radix place values.
-/

open OMA.S_oeis_a373848

namespace PrimorialInverse

lemma weight_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (w : ℕ → ℕ) :
    (a * b).factorization.sum (fun r e => e * w r) =
      a.factorization.sum (fun r e => e * w r) +
      b.factorization.sum (fun r e => e * w r) := by
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

end PrimorialInverse

theorem OMA.solution : OMA.R_oeis_a373848_R1_H1_R2.H3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    cases n with
    | zero => simp [go]
    | succ n =>
      have hp := Nat.prime_nth_prime k
      obtain ⟨hpos, htail⟩ := ih _ (Nat.div_lt_self (Nat.succ_pos n) hp.one_lt) (k + 1)
      rw [go]
      refine ⟨Nat.mul_pos (pow_pos hp.pos _) hpos, ?_⟩
      rw [PrimorialInverse.weight_mul (pow_ne_zero _ hp.ne_zero) hpos.ne'
          (fun r => ∏ i ∈ Finset.range (Nat.primeCounting' r), Nat.nth Nat.Prime i),
        hp.factorization_pow, Finsupp.sum_single_index (by simp), htail,
        Nat.primeCounting'_nth_eq, Finset.prod_range_succ]
      linear_combination (∏ i ∈ Finset.range k, Nat.nth Nat.Prime i) *
        (Nat.mod_add_div (n + 1) (Nat.nth Nat.Prime k))

