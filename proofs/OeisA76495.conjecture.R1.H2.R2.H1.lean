import OMAReductions.R_OeisA76495_conjecture_R1_H2_R2

-- Credit: @ihor-sokoliuk

/-! # A telescoping divisor-sum bound with restricted prime support -/

open Finset ArithmeticFunction

namespace OMA.SigmaSupport

lemma geometric_bound {q : ℕ} (hq : q.Prime) (e : ℕ) :
    sigma 1 (q^e) * (q-1) ≤ q * q^e := by
  have hh := geom_sum_mul_add (q-1) (e+1)
  rw [Nat.sub_add_cancel (by have := hq.two_le; omega : 1 ≤ q), pow_succ'] at hh
  rw [sigma_one_apply_prime_pow hq]
  omega

/-- Insert possible bases in increasing order. At a present prime q the
factor q−1 cancels the bound already obtained. A missing base only relaxes
the right-hand side. -/
lemma telescope (a : ℕ → ℕ) (k : ℕ) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ q ≤ k+1) :
    (∏ q ∈ s, sigma 1 (q ^ a q)) ≤ (k+1) * ∏ q ∈ s, q ^ a q := by
  induction k generalizing s with
  | zero =>
    have he : s = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro q hq
      have ht := (hs q hq).1.two_le
      have hu := (hs q hq).2
      omega
    simp [he]
  | succ k ih =>
    by_cases h : k+2 ∈ s
    · have hp := (hs _ h).1
      have hsub : ∀ q ∈ s.erase (k+2), q.Prime ∧ q ≤ k+1 := by
        intro q hq
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hq
        obtain ⟨hpq, hle⟩ := hs q hm
        exact ⟨hpq, by omega⟩
      have hh := ih (s.erase (k+2)) hsub
      have hlocal := geometric_bound hp (a (k+2))
      rw [show k+2-1 = k+1 by omega] at hlocal
      rw [← Finset.mul_prod_erase s _ h, ← Finset.mul_prod_erase s (fun q => q ^ a q) h]
      calc
        _ ≤ sigma 1 ((k+2) ^ a (k+2)) *
            ((k+1) * ∏ q ∈ s.erase (k+2), q ^ a q) :=
          Nat.mul_le_mul_left _ hh
        _ = (sigma 1 ((k+2) ^ a (k+2)) * (k+1)) *
            ∏ q ∈ s.erase (k+2), q ^ a q := by rw [mul_assoc]
        _ ≤ ((k+2) * (k+2) ^ a (k+2)) * ∏ q ∈ s.erase (k+2), q ^ a q :=
          Nat.mul_le_mul_right _ hlocal
        _ = _ := by rw [mul_assoc]
    · have hsub : ∀ q ∈ s, q.Prime ∧ q ≤ k+1 := by
        intro q hq
        obtain ⟨hpq, hle⟩ := hs q hq
        have hne : q ≠ k+2 := by rintro rfl; exact h hq
        exact ⟨hpq, by omega⟩
      exact (ih s hsub).trans (Nat.mul_le_mul_right _ (by omega))

end OMA.SigmaSupport

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R1_H2_R2.H1 := by
  intro m p hm hp hsm
  have hprod := OMA.SigmaSupport.telescope (fun q => m.factorization q) (p-2)
    m.primeFactors (fun q hq => ⟨Nat.prime_of_mem_primeFactors hq, by
      have := hsm q hq
      omega⟩)
  have hσ : sigma 1 m = ∏ q ∈ m.primeFactors, sigma 1 (q ^ m.factorization q) :=
    isMultiplicative_sigma.multiplicative_factorization _ hm
  rw [← hσ, ← Nat.prod_primeFactors_pow_factorization hm, show p-2+1 = p-1 by omega] at hprod
  exact hprod
