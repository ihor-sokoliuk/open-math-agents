import OMAReductions.R_Green23_green_23_R1_H2_R2

/-!
# Squared linear forms dominate the trivial atom

Credit: @ihor-sokoliuk
-/

open MeasureTheory Finset
open scoped Classical

namespace RatioSquares

/-- Pointwise Gram expansion. -/
lemma gram {N : ℕ} (a : Fin N → ℝ) (z : Fin N → ℂ) :
    ∑ p : Fin N × Fin N, a p.1 * a p.2 * (z p.1 * star (z p.2)).re =
      ‖∑ i, (a i : ℂ) * z i‖ ^ 2 := by
  have h : (∑ i, (a i : ℂ) * z i) * star (∑ i, (a i : ℂ) * z i) =
      ∑ p : Fin N × Fin N,
        ((a p.1 * a p.2 : ℝ) : ℂ) * (z p.1 * star (z p.2)) := by
    rw [star_sum, sum_mul, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  apply_fun Complex.re at h
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.re_sum] at h
  simpa [Complex.mul_re] using h.symm

/-- Unit coordinates bound each kernel integrand in norm. -/
lemma term (σ : Measure (ℕ → ℂ)) [IsFiniteMeasure σ]
    (hu : ∀ᵐ f ∂σ, ∀ r : ℕ, 0 < r → ‖f r‖ = 1)
    (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun f => f r * star (f s)) σ := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [hu] with f hf
  simp [hf r hr, hf s hs]

lemma atom_bound : OMA.R_Green23_green_23_R1_H2_R2.H2 := by
  intro σ fin hu K hk N x a
  let t : ℕ → ℂ := fun _ => 1
  let S : Set (ℕ → ℂ) := {t}
  let F := fun (p : Fin N × Fin N) (f : ℕ → ℂ) =>
    a p.1 * a p.2 * (f (x p.1+1) * star (f (x p.2+1))).re
  have hi (p : Fin N × Fin N) : Integrable (F p) σ :=
    (RatioSquares.term σ hu _ _ (Nat.succ_pos _) (Nat.succ_pos _)).re.const_mul _
  have he (p : Fin N × Fin N) :
      (∫ f, F p f ∂σ) = a p.1 * a p.2 * K (x p.1+1) (x p.2+1) := by
    unfold F
    rw [integral_const_mul]
    congr 1
    have h := integral_re (RatioSquares.term σ hu (x p.1+1) (x p.2+1)
      (Nat.succ_pos _) (Nat.succ_pos _))
    rw [hk _ _ (Nat.succ_pos _) (Nat.succ_pos _)] at h
    exact h
  have hs : MeasurableSet S := measurableSet_singleton _
  have hm : ∀ f, S.indicator (fun _ => (∑ i, a i) ^ 2) f ≤ ∑ p, F p f := by
    intro f
    unfold F
    rw [RatioSquares.gram a (fun i => f (x i+1))]
    by_cases hf : f ∈ S
    · rw [Set.indicator_of_mem hf]
      have hft : f = t := hf
      simp [hft,t,← Complex.ofReal_sum]
    rw [Set.indicator_of_notMem hf]
    exact sq_nonneg _
  have h := integral_mono ((integrable_const _).indicator hs)
    (integrable_finsetSum univ fun p _ => hi p) hm
  rw [integral_indicator_const _ hs, smul_eq_mul,
    integral_finsetSum univ (fun p _ => hi p)] at h
  simp_rw [he] at h
  exact h

/-- Unconditional special case of the spectral recurrence for a large atom. -/
lemma euler_brick (σ : Measure (ℕ → ℂ)) [IsFiniteMeasure σ]
    (hatom : σ.real Set.univ < 3 * σ.real {fun _ => (1 : ℂ)})
    (hphase : ∀ᵐ f ∂σ, (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
      ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s)
    (K : ℕ → ℕ → ℝ)
    (hk : ∀ r s : ℕ, 0 < r → 0 < s → (∫ f, f r * star (f s) ∂σ) = (K r s : ℂ)) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ 0 < K (m ^ 2 - n ^ 2) (2 * m * n) :=
  OMA.R_Green23_green_23_R1_H2_R2.third_atom atom_bound σ hatom hphase K hk

end RatioSquares

theorem OMA.solution : OMA.R_Green23_green_23_R1_H2_R2.H2 := by
  exact RatioSquares.atom_bound

