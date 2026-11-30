import Mathlib

/-! Worst-case performance of the two modular tests in MathOverflow 298698:
a common trinomial factor detectable only in one prime progression, and a
coprime sparse pair with an exactly prescribed depth of common 2-adic lifts.
Source: https://mathoverflow.net/questions/298698
Contributed by @ihor-sokoliuk. -/

namespace OMA.S_mo_298698

open Polynomial

/-- Three nonzero coefficients and exponents of binary length O(m+1). -/
noncomputable def rareRoot (m : ℕ) (R : Type*) [CommRing R] : R[X] :=
  X ^ (2 * 2 ^ (m+1)) - X ^ (2 ^ (m+1)) + 1

/-- Pair this polynomial with the linear polynomial X−2. -/
noncomputable def longLift (D : ℕ) (R : Type*) [CommRing R] : R[X] :=
  X ^ D + X - C 2

theorem main :
    (∀ m : ℕ,
      (∃ g : ℚ[X], 0 < g.natDegree ∧ g ∣ rareRoot m ℚ ∧ g ∣ X * rareRoot m ℚ) ∧
      ∀ p : ℕ, p.Prime →
        ((∃ a : ZMod p, (rareRoot m (ZMod p)).IsRoot a ∧
          (X * rareRoot m (ZMod p)).IsRoot a) ↔ 2^(m+2)*3 ∣ p-1)) ∧
    (∀ D : ℕ, IsCoprime (X - C (2 : ℚ)) (longLift D ℚ) ∧
      ∀ k : ℕ, (∃ a : ZMod (2^k), a - 2 = 0 ∧ (longLift D _).eval a = 0) ↔ k ≤ D) := by
  sorry

end OMA.S_mo_298698
