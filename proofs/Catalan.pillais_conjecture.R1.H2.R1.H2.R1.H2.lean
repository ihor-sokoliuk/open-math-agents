import OMAReductions.R_Catalan_pillais_conjecture_R1_H2_R1_H2_R1

/-!
# Radical divisibility with a finite set of exceptional primes

Credit: @ihor-sokoliuk

The shift e+1 accounts for the one copy of each prime already
present in N. This lemma is unconditional for all positive N,S.
-/

namespace PillaiRadical

open UniqueFactorizationMonoid

lemma collect {N S e : ℕ}
    (localPow : ∀ q : ℕ, q.Prime → q ∣ N → ¬ q ∣ S → q^(e+1) ∣ N) :
    radical N ^ (e+1) ∣ S^e * N := by
  rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq ne
    exact Nat.coprime_iff_isRelPrime.mp (Nat.coprime_pow_primes _ _
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) ne)
  · intro q mem
    have div := Nat.dvd_of_mem_primeFactors mem
    by_cases exc : q ∣ S
    · rw [pow_succ]
      exact Nat.mul_dvd_mul (pow_dvd_pow_of_dvd exc _) div
    · exact dvd_mul_of_dvd_right
        (localPow q (Nat.prime_of_mem_primeFactors mem) div exc) _

lemma extract {N S e : ℕ} (hn : 0 < N) (globalPow : radical N ^ (e+1) ∣ S^e * N)
    (q : ℕ) (prime : q.Prime) (div : q ∣ N) (outside : ¬ q ∣ S) : q^(e+1) ∣ N := by
  have qr : q ∣ radical N := by
    rw [Nat.radical_eq_prod_primeFactors]
    exact Finset.dvd_prod_of_mem (fun p => p)
      (Nat.mem_primeFactors.mpr ⟨prime,div,hn.ne'⟩)
  have co := ((prime.coprime_iff_not_dvd.mpr outside).pow_left (e+1)).pow_right e
  exact co.dvd_of_dvd_mul_left ((pow_dvd_pow_of_dvd qr _).trans globalPow)

end PillaiRadical

theorem OMA.solution : OMA.R_Catalan_pillais_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro N S e hn _
  exact ⟨PillaiRadical.collect, PillaiRadical.extract hn⟩

