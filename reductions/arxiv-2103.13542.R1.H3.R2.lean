import OMAReductions.R_arxiv_2103_13542_R1

/-!
# Diagonal moments and simultaneous large values

Following the weighted-character formulation of parent R1 (PR 75079), reduce
its exponent-uniform asymptotic to diagonal moments and absolute mixed
moments of distinct pairs. The deterministic transfer also applies when k=1.
-/
namespace OMA.R_arxiv_2103_13542_R1_H3_R2

open Filter Asymptotics

/-- The aggregate of the individual diagonal moments has a positive leading constant. -/
def H1 : Prop := ∀ (q : ℕ) [NeZero q] (a : ℕ), Nat.Coprime a q → ∀ k : ℝ, 0 < k → k ≠ 1 →
  ∃ c : ℝ, 0 < c ∧ IsEquivalent atTop
    (fun T : ℝ => ∫ t in T..(2*T), ∑ χ : DirichletCharacter ℂ q,
      ‖star (χ a) * χ.LFunction (1/2+t*Complex.I)‖ ^ (2*k))
    (fun T : ℝ => c * (T * Real.log T ^ (k^2)))

/-- The ordered distinct-pair absolute mixed moment is of smaller order. -/
def H2 : Prop := ∀ (q : ℕ) [NeZero q] (a : ℕ), Nat.Coprime a q → ∀ k : ℝ, 0 < k → k ≠ 1 →
  (fun T : ℝ => ∫ t in T..(2*T), ∑ χ : DirichletCharacter ℂ q, ∑ ν : DirichletCharacter ℂ q,
    if χ = ν then (0:ℝ) else ‖star (χ a) * χ.LFunction (1/2+t*Complex.I)‖ ^ k *
      ‖star (ν a) * ν.LFunction (1/2+t*Complex.I)‖ ^ k) =o[atTop]
    (fun T : ℝ => T * Real.log T ^ (k^2))

/-- Transfer for arbitrary continuous finite families and all positive real exponents. -/
def H3 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (v : ℝ → I → ℂ),
  Continuous v → ∀ k : ℝ, 0 < k → ∀ c : ℝ, 0 < c →
  IsEquivalent atTop (fun T : ℝ => ∫ t in T..(2*T), ∑ i, ‖v t i‖^(2*k))
    (fun T : ℝ => c*(T * Real.log T ^ (k^2))) →
  (fun T : ℝ => ∫ t in T..(2*T), ∑ i, ∑ j,
    if i = j then (0:ℝ) else ‖v t i‖^k * ‖v t j‖^k) =o[atTop]
    (fun T : ℝ => T * Real.log T ^ (k^2)) →
  IsEquivalent atTop (fun T : ℝ => ∫ t in T..(2*T), ‖∑ i, v t i‖^(2*k))
    (fun T : ℝ => c*(T * Real.log T ^ (k^2)))

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2103_13542_R1.H3 := by
  intro hD hM transfer q _ a ha k hk hk'
  obtain ⟨c,hc,hD⟩ := hD q a ha k hk hk'
  refine ⟨c,hc,transfer _ (fun t (χ : DirichletCharacter ℂ q) =>
    star (χ a) * χ.LFunction (1/2+t*Complex.I)) ?_ k hk c hc hD (hM q a ha k hk hk')⟩
  apply continuous_pi
  intro χ
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (DirichletCharacter.differentiableAt_LFunction χ _ ?_).continuousAt.comp
  · fun_prop
  · left
    intro h
    have := congrArg Complex.re h
    norm_num [Complex.add_re, Complex.mul_re] at this

end OMA.R_arxiv_2103_13542_R1_H3_R2
