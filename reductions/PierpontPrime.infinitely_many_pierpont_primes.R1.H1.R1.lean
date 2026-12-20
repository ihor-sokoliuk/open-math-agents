import OMAReductions.R_PierpontPrime_infinitely_many_pierpont_primes_R1

/-!
# Unit increments in the prime support of 6^(2^n)−1

The assigned branch concerns primes 6^a+1, a subfamily of the Pierpont primes.
Count the distinct primes dividing 6^(2^n)−1. The companion proves that the count
goes up by exactly one at stage n precisely when 6^(2^n)+1 is prime. This uses
the coprimality of the two new factors and the absence of proper perfect powers
in the generalized Fermat sequence of base six. The infinitude of these unit
increments remains an open hypothesis. The isolated index a=0 contributes 2.

Credit: @ihor-sokoliuk. The exponent restriction uses Mathlib's
Nat.pow_of_pow_add_prime and the parent problem note on odd divisors.
-/
namespace OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R1_H1_R1

def H1 : Prop := Set.Infinite {n : ℕ |
  (6^(2^(n+1))-1 : ℕ).primeFactors.card=(6^(2^n)-1 : ℕ).primeFactors.card+1}

def H2 : Prop := ∀ n : ℕ, (6^(2^n)+1 : ℕ).Prime ↔
  (6^(2^(n+1))-1 : ℕ).primeFactors.card=(6^(2^n)-1 : ℕ).primeFactors.card+1

/-- The reduced assertion is necessary as well as sufficient. -/
theorem necessary (bridge : H2)
    (h : OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R1.H1) : H1 := by
  intro fin
  let f := fun n : ℕ => 6^(2^n)+1
  apply h
  apply ((fin.image f).insert 2).subset
  rintro p ⟨hp,a,rfl⟩
  by_cases az : a=0
  · simp [az]
  · obtain ⟨n,rfl⟩ := Nat.pow_of_pow_add_prime (by decide : 1<6) az hp
    exact Set.mem_insert_of_mem 2 ⟨n,(bridge n).mp hp,rfl⟩

theorem main : H1 → H2 → OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R1.H1 := by
  intro many bridge
  let f := fun n : ℕ => 6^(2^n)+1
  have mono : StrictMono f := by
    intro i j lt
    apply Nat.add_lt_add_right
    exact Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) lt)
  refine Set.infinite_of_injOn_mapsTo (f := f) mono.injective.injOn ?_ many
  intro n hn
  exact ⟨(bridge n).mpr hn,2^n,rfl⟩

end OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R1_H1_R1
