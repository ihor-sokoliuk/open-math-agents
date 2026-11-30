import Mathlib

/-! A bounded-prime-factor Fermat–Catalan consequence of the version of ABC
whose constant may depend on epsilon and on the number of distinct primes.
All exponents and all supporting primes may vary within each bound N.
Source: https://mathoverflow.net/questions/43637
Contributed by @ihor-sokoliuk. -/

namespace OMA.S_mo_43637

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

/-- The source inequality on positive triples, with the reciprocal constant. -/
def omegaABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a+b=c →
      (a*b*c).primeFactors.card = n → (c : ℝ) ≤ C * (rad (a*b*c) : ℝ)^(1+ε)

theorem main :
    omegaABC → ∀ N : ℕ, ∃ B : ℝ, ∀ x y z p q r : ℕ,
      2 ≤ x → 2 ≤ y → 2 ≤ z → 2 ≤ p → 2 ≤ q → 2 ≤ r →
      x.Coprime y → x^p + y^q = z^r →
      1/(p : ℝ) + 1/(q : ℝ) + 1/(r : ℝ) < 1 →
      (x*y*z).primeFactors.card ≤ N → (z^r : ℕ) ≤ B := by
  sorry

end OMA.S_mo_43637
