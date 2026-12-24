import OMAReductions.R_mo_411943_R1

/-!
# Dyadic high moments of reciprocal zeta derivatives

The open input is an unnormalized (n+1)-st moment up to height 2ⁿ
on any finite sample of at most 4ⁿ positive-ordinate zeros. These are
cumulative height ranges. The analytic hypotheses, cutoff convention,
and critical exponent 1/3 are those of @green1052's parent R1.
The deterministic moment-to-maximum equivalence is the second child.
-/
namespace OMA.R_mo_411943_R1_H1_R1
open OMA.S_mo_411943
open Finset

/-- The remaining dyadic finite-sample high-moment bound. -/
def H1 : Prop := RiemannHypothesis →
  (∀ ρ : ℂ,IsZeroUpTo ρ.im ρ → deriv riemannZeta ρ ≠ 0) →
  ∀ ε : ℝ,0<ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Finset ℂ, S.card≤4^n →
  (∀ ρ∈S,IsZeroUpTo ((2:ℝ)^n) ρ) →
  (∑ ρ∈S,(inverseDerivative ρ)^(n+1)) ≤ (((2:ℝ)^n)^(1/3+ε))^(n+1)

/-- Deterministic equivalence for any nonnegative observable and nested samples. -/
def H2 : Prop := ∀ (Z : ℝ→Set ℂ) (f : ℂ→ℝ), Monotone Z → (∀ z,0≤f z) →
  ((∀ ε : ℝ,0<ε → ∃ T₀ : ℝ,1≤T₀ ∧ ∀ T ≥ T₀,∀ z∈Z T,f z≤T^(1/3+ε)) ↔
    (∀ ε : ℝ,0<ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Finset ℂ, S.card≤4^n →
       (∀ z∈S,z∈Z ((2:ℝ)^n)) → (∑ z∈S,(f z)^(n+1)) ≤ (((2:ℝ)^n)^(1/3+ε))^(n+1)))

theorem main : H1 → H2 → OMA.R_mo_411943_R1.H1 := by
  intro moment bridge rh simple
  let Z := fun T : ℝ => {ρ : ℂ | IsZeroUpTo T ρ}
  have mono : Monotone Z := by
    rintro s t st ρ ⟨a,b,c,d,zero⟩
    exact ⟨a,b,c,d.trans st,zero⟩
  have nonneg (ρ : ℂ) : 0 ≤ inverseDerivative ρ := by unfold inverseDerivative;positivity
  exact (bridge Z inverseDerivative mono nonneg).mpr (moment rh simple)

end OMA.R_mo_411943_R1_H1_R1
