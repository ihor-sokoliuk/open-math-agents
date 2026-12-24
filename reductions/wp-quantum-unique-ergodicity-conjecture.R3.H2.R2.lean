import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R3

/-!
# Vanishing quantum-limit coefficients from dyadic trace moments

Compress multiplication by a fixed observable to an orthonormal family
at a single energy. An unnormalized even trace moment controls every
unit linear combination, including those varying with energy. No
simplicity or uniform multiplicity bound is required. The volume
normalization follows the proof in the parent reduction R3.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H2_R2

open scoped BigOperators ContDiff Manifold Matrix
open Filter Manifold MeasureTheory
open OMA.S_wp_quantum_unique_ergodicity_conjecture
  (Coordinates Ambient NegativelyCurved IsInducedVolume IsLaplaceEigenfunction)

/-- Finite orthonormal spanning at each sufficiently high energy.
The empty family is allowed when the solution space is zero. -/
def H1 : Prop :=
  ∀ (d e : ℕ), 2 ≤ d →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
  ∀ embed : M → Ambient e,
    IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
    NegativelyCurved (d := d) embed →
  ∀ μ : Measure M, IsInducedVolume (d := d) embed μ →
    0 < μ Set.univ → μ Set.univ < ⊤ →
    let ν := (μ Set.univ)⁻¹ • μ
    ∀ᶠ E : ℝ in atTop, ∃ (N : ℕ) (u : Fin N → M → ℝ),
      (∀ i, IsLaplaceEigenfunction (d := d) embed (u i) E) ∧
      (∀ i j, (∫ y, u i y * u j y ∂ν) = if i = j then 1 else 0) ∧
      ∀ g : M → ℝ, IsLaplaceEigenfunction (d := d) embed g E →
        ∃ x : Fin N → ℝ, ∀ y, g y = ∑ i, x i * u i y

/-- Open trace estimate. The order can grow with the energy.
The bound is required only for single-energy orthonormal families. -/
def H2 : Prop :=
  ∀ (d e : ℕ), 2 ≤ d →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
  ∀ embed : M → Ambient e,
    IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
    NegativelyCurved (d := d) embed →
  ∀ μ : Measure M, IsInducedVolume (d := d) embed μ →
    0 < μ Set.univ → μ Set.univ < ⊤ →
    let ν := (μ Set.univ)⁻¹ • μ
    ∀ (ψ : M → ℝ) (lam : ℝ), 0 < lam →
      IsLaplaceEigenfunction (d := d) embed ψ lam →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ E : ℝ in atTop, ∃ r : ℕ,
      ∀ (N : ℕ) (u : Fin N → M → ℝ),
        (∀ i, IsLaplaceEigenfunction (d := d) embed (u i) E) →
        (∀ i j, (∫ y, u i y * u j y ∂ν) = if i = j then 1 else 0) →
        let A : Matrix (Fin N) (Fin N) ℝ := fun i j => ∫ y, ψ y * u i y * u j y ∂ν
        (A ^ (2 ^ (r + 1) : ℕ)).trace ≤ ε ^ (2 ^ (r + 1) : ℕ)

/-- A finite matrix estimate with no dependence on the dimension. -/
def H3 : Prop :=
  ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ), A.IsSymm →
    ∀ x : Fin N → ℝ, (∑ i, x i ^ 2) = 1 →
    ∀ r : ℕ, |x ⬝ᵥ (A *ᵥ x)| ^ (2 ^ (r + 1) : ℕ) ≤ (A ^ (2 ^ (r + 1) : ℕ)).trace

theorem compression {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (ν : Measure M) [IsFiniteMeasure ν]
    {N : ℕ} (u : Fin N → M → ℝ) (hu : ∀ i, Continuous (u i)) (x : Fin N → ℝ)
    (g : M → ℝ) (hg : ∀ y, g y = ∑ i, x i * u i y) (ψ : M → ℝ) (hψ : Continuous ψ) :
    let A : Matrix (Fin N) (Fin N) ℝ := fun i j => ∫ y, ψ y * u i y * u j y ∂ν
    (∫ y, ψ y * (g y) ^ 2 ∂ν) = x ⬝ᵥ (A *ᵥ x) := by
  intro A
  let q := fun (i j : Fin N) (y : M) => x i * ((ψ y * u i y * u j y) * x j)
  have hi (i j : Fin N) : Integrable (q i j) ν := by
    have hq : Continuous (q i j) :=
      continuous_const.mul (((hψ.mul (hu i)).mul (hu j)).mul continuous_const)
    exact hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (fun y => ψ y * (g y) ^ 2) = fun y => ∑ i, ∑ j, q i j y := by
    funext y
    rw [hg y, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [q]
    ring
  rw [he, integral_finsetSum]
  · rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    change _ = x i * ∑ j, A i j * x j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [q, A]
    rw [integral_const_mul, integral_mul_const]
  · exact fun i _ => integrable_finsetSum _ (fun j _ => hi i j)

theorem coefficient_norm {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (ν : Measure M) [IsFiniteMeasure ν]
    {N : ℕ} (u : Fin N → M → ℝ) (hu : ∀ i, Continuous (u i)) (x : Fin N → ℝ)
    (g : M → ℝ) (hg : ∀ y, g y = ∑ i, x i * u i y)
    (hortho : ∀ i j, (∫ y, u i y * u j y ∂ν) = if i = j then 1 else 0)
    (hnorm : ∫ y, (g y) ^ 2 ∂ν = 1) : (∑ i, x i ^ 2) = 1 := by
  have he := compression ν u hu x g hg (fun _ => 1) continuous_const
  dsimp only at he
  simp only [one_mul, hnorm, hortho] at he
  simpa [dotProduct, Matrix.mulVec, ite_mul, sq] using he.symm

theorem observable_bound (htrace : H3) {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (ν : Measure M) [IsFiniteMeasure ν]
    {N : ℕ} (u : Fin N → M → ℝ) (hu : ∀ i, Continuous (u i)) (x : Fin N → ℝ)
    (g : M → ℝ) (hg : ∀ y, g y = ∑ i, x i * u i y)
    (hortho : ∀ i j, (∫ y, u i y * u j y ∂ν) = if i = j then 1 else 0)
    (hnorm : ∫ y, (g y) ^ 2 ∂ν = 1)
    (ψ : M → ℝ) (hψ : Continuous ψ) (ε : ℝ) (hε : 0 < ε) (r : ℕ) :
    let A : Matrix (Fin N) (Fin N) ℝ := fun i j => ∫ y, ψ y * u i y * u j y ∂ν
    (A ^ (2 ^ (r + 1) : ℕ)).trace ≤ ε ^ (2 ^ (r + 1) : ℕ) →
    |∫ y, ψ y * (g y) ^ 2 ∂ν| ≤ ε := by
  intro A hA
  have hs : A.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    dsimp only [A]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by ring
  have hx := coefficient_norm ν u hu x g hg hortho hnorm
  have hc : (∫ y, ψ y * (g y) ^ 2 ∂ν) = x ⬝ᵥ (A *ᵥ x) :=
    compression ν u hu x g hg ψ hψ
  rw [hc]
  exact le_of_pow_le_pow_left₀ (by positivity) hε.le ((htrace N A hs x hx r).trans hA)

theorem main : H1 → H2 → H3 → OMA.R_wp_quantum_unique_ergodicity_conjecture_R3.H2 := by
  intro hspan hmom htrace d e hd M _ _ _ _ _ _ _ _ _ embed hemb hneg μ hvol hpos hfin
    f energy hf he hn m _ φ hφ hweak ψ lam hlam hψ
  let ν : Measure M := (μ Set.univ)⁻¹ • μ
  have hν : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos.ne' hfin.ne
  have hfreq : Tendsto (fun k => energy (φ k)) atTop atTop := he.comp hφ.tendsto_atTop
  have hc : Continuous ψ := hψ.1.continuous
  have bound (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ k in atTop, |∫ y, ψ y * (f (φ k) y) ^ 2 ∂ν| ≤ ε := by
    have hs := hspan d e hd M embed hemb hneg μ hvol hpos hfin
    have ht := hmom d e hd M embed hemb hneg μ hvol hpos hfin ψ lam hlam hψ ε hε
    filter_upwards [hfreq.eventually hs, hfreq.eventually ht] with k hsk htk
    obtain ⟨N, u, hu, ho, hg⟩ := hsk
    obtain ⟨x, hx⟩ := hg (f (φ k)) (hf (φ k))
    obtain ⟨r, hr⟩ := htk
    exact observable_bound htrace ν u (fun i => (hu i).1.continuous) x
      (f (φ k)) hx ho (hn (φ k)) ψ hc ε hε r (hr N u hu ho)
  by_contra hne
  have hp := abs_pos.mpr hne
  have hh := (hweak ψ hc).abs.eventually (Ioi_mem_nhds (half_lt_self hp))
  obtain ⟨k, hk, hk'⟩ := (hh.and (bound _ (half_pos hp))).exists
  exact (not_lt_of_ge hk') hk

end OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H2_R2

