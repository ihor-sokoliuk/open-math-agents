import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1

/-! # Meromorphic continuation from polynomial series on expanding disks

The interpolation inputs use just the real samples `c+1/(j+1)`.
The summable majorant controls all partial sums on one disk at a time.
A positive lower bound along a subsequence at each denominator root prevents
a common zero. Each disk can use independent polynomials and majorants.

The [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.lean)
specifies the real-ray conclusion for fields of degree greater than one.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R3
open Filter Set Metric
open scoped Topology

/-- Arithmetic input on the original L-series. -/
def H1 : Prop :=
  let disk := fun (c : ℝ) (n : ℕ) => ball (c : ℂ) ((n:ℝ)+2)
  let rayDomain := fun c : ℝ => {z : ℂ | c-1 < z.re}
  let sample := fun (c : ℝ) (j : ℕ) => ((c + 1/((j:ℝ)+1) : ℝ) : ℂ)
  let data := fun (f : ℂ → ℂ) (c : ℝ) =>
    AnalyticOnNhd ℂ f (rayDomain c) ∧
    ∀ n : ℕ, ∃ Q : Polynomial ℂ, ∃ P : ℕ → Polynomial ℂ, ∃ u : ℕ → ℝ,
      Q.eval (c:ℂ)=1 ∧ Summable u ∧
      (∀ j z, z ∈ disk c n → ‖(P j).eval z‖ ≤ u j) ∧
      (∀ j, Tendsto (fun m : ℕ => ∑ i ∈ Finset.range m, (P i).eval (sample c j))
         atTop (𝓝 (f (sample c j) * Q.eval (sample c j)))) ∧
      (∀ z ∈ disk c n, Q.eval z=0 → ∃ ε : ℝ, 0<ε ∧
         ∃ᶠ m : ℕ in atTop, ε ≤ ‖∑ i ∈ Finset.range m, (P i).eval z‖)
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K → ∃ c : ℝ, data (WeierstrassCurve.LSeries E) c

/-- Complex analytic interpolation and gluing, for an arbitrary initial function. -/
def H2 : Prop :=
  let disk := fun (c : ℝ) (n : ℕ) => ball (c : ℂ) ((n:ℝ)+2)
  let rayDomain := fun c : ℝ => {z : ℂ | c-1 < z.re}
  let sample := fun (c : ℝ) (j : ℕ) => ((c + 1/((j:ℝ)+1) : ℝ) : ℂ)
  let data := fun (f : ℂ → ℂ) (c : ℝ) =>
    AnalyticOnNhd ℂ f (rayDomain c) ∧
    ∀ n : ℕ, ∃ Q : Polynomial ℂ, ∃ P : ℕ → Polynomial ℂ, ∃ u : ℕ → ℝ,
      Q.eval (c:ℂ)=1 ∧ Summable u ∧
      (∀ j z, z ∈ disk c n → ‖(P j).eval z‖ ≤ u j) ∧
      (∀ j, Tendsto (fun m : ℕ => ∑ i ∈ Finset.range m, (P i).eval (sample c j))
         atTop (𝓝 (f (sample c j) * Q.eval (sample c j)))) ∧
      (∀ z ∈ disk c n, Q.eval z=0 → ∃ ε : ℝ, 0<ε ∧
         ∃ᶠ m : ℕ in atTop, ε ≤ ‖∑ i ∈ Finset.range m, (P i).eval z‖)
  ∀ (f : ℂ → ℂ) (c : ℝ), data f c →
    ∃ L : ℂ → ℂ, Meromorphic L ∧ Set.EqOn L f (rayDomain c)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1.H2 := by
  intro arithmetic glue K _ _ _ E _ degree
  obtain ⟨c, data⟩ := arithmetic K E degree
  obtain ⟨L, hm, heq⟩ := glue _ c data
  exact ⟨L, hm, c-1, fun _ hx => heq hx⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R3

