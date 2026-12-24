import OMAReductions.R_Erdos942_erdos_942_R2_H2_R1

/-!
# Unique squarefree cubic base for powerful numbers

Write a positive powerful number as r²b with b squarefree. Each prime
dividing b must also divide r, since the full exponent is at least two.
So b divides r, and the parity of each exponent uniquely determines b.
-/
-- Credit: @ihor-sokoliuk

theorem OMA.solution : OMA.R_Erdos942_erdos_942_R2_H2_R1.H2 := by
  intro m hm h
  obtain ⟨b, r, hb, hr, he, hs⟩ := Nat.sq_mul_squarefree_of_pos hm
  have bd : b ∣ r := by
    apply (Nat.factorization_le_iff_dvd hb.ne' hr.ne').mp
    intro p
    by_cases hp : p ∈ b.primeFactors
    · obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
      have hm' : p ∣ m := he ▸ dvd_mul_of_dvd_right hd (r ^ 2)
      have hf := (hp.pow_dvd_iff_le_factorization hm.ne').mp
        (h p (Nat.mem_primeFactors.mpr ⟨hp, hm', hm.ne'⟩))
      rw [← he, Nat.factorization_mul (pow_ne_zero _ hr.ne') hb.ne',
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hf
      have := hs.natFactorization_le_one p
      omega
    · have h0 : b.factorization p = 0 := by
        rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact h0.le.trans (Nat.zero_le _)
  obtain ⟨a, ha⟩ := bd
  have hab : m = a ^ 2 * b ^ 3 := by rw [← he, ha]; ring
  refine ⟨b, ⟨hs, a, hab⟩, ?_⟩
  rintro c ⟨hc, d, hd⟩
  have hf : ∀ x y : ℕ, m = x ^ 2 * y ^ 3 → ∀ p : ℕ,
      m.factorization p = 2 * x.factorization p + 3 * y.factorization p := by
    intro x y hxy p
    have h0 : x ^ 2 * y ^ 3 ≠ 0 := hxy ▸ hm.ne'
    rw [hxy, Nat.factorization_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
    simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  apply Nat.factorization_inj hc.ne_zero hb.ne'
  ext p
  have hb1 := hs.natFactorization_le_one p
  have hc1 := hc.natFactorization_le_one p
  have heq := (hf a b hab p).symm.trans (hf d c hd p)
  omega

