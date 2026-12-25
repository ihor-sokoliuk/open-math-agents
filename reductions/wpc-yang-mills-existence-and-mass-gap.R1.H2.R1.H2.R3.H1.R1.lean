import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3

-- Credit: @ihor-sokoliuk

/-! # Sampled resolvent moments of individual field words

This reduction uses the normalization and positive-energy restriction of
@ururk's parent reduction. All sampling choices are local to one word. -/

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Filter Set
open scoped Topology

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3_H1_R1

/-- Sharp finite-measure criterion. An atom at b is allowed. The moment
prefactor can be any fixed upper bound on the positive-energy mass. -/
def H1 : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (E : X → ℝ), Measurable E → ∀ b C : ℝ, 0 < b → μ.real {p | 0 < E p} ≤ C →
    ((∃ M : ℝ, ∀ t : ℝ, 0 ≤ t →
      (∫ p in {p | 0 < E p}, Real.exp (t * (0 - E p)) ∂μ) ≤ M * Real.exp (-(b*t))) ↔
        μ {p | 0 < E p ∧ E p < b} = 0) ∧
    ((∃ᶠ n : ℕ in atTop,
      (∫ p in {p | 0 < E p}, ((1 + E p)⁻¹)^n ∂μ) ≤ C * ((1 + b)⁻¹)^n) ↔
        μ {p | 0 < E p ∧ E p < b} = 0)

/-- No continuous-time estimates or unknown multiplicative constants.
The geometric rate and the unbounded sampling set may vary with w. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    let v := fun w : List (T.labels.carrier × TestFunction) =>
      let x := (T.theory.fields.vector w).1
      ((1 + ‖x‖ : ℝ) : ℂ)⁻¹ • x
    ∀ w, ∃ k : ℕ, ∃ᶠ n : ℕ in atTop,
      (∫ p in {p | 0 < time p}, ((1 + time p)⁻¹)^n
        ∂T.theory.energyMomentum.diagonal (v w)) ≤ (((k : ℝ) + 1) / (k + 2))^n

lemma normalized_mass {H : HilbertSpace} (P : EnergyMomentumMeasure H)
    {x : H.carrier} (hx : ‖x‖ ≤ 1) :
    (P.diagonal x).real {p | 0 < time p} ≤ 1 := by
  calc
    _ ≤ (P.diagonal x).real univ := measureReal_mono (subset_univ _)
    _ = ‖x‖^2 := by
      rw [OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3.diagonal_norm P x MeasurableSet.univ,
        P.univ, ContinuousLinearMap.id_apply]
    _ ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg x) hx 2

lemma reciprocal_rate (k : ℕ) :
    (1 + 1 / ((k : ℝ) + 1))⁻¹ = ((k : ℝ) + 1) / (k + 2) := by
  field_simp
  ring

/-- Reducing the threshold to a reciprocal keeps the smaller open band
null. Normalization gives the unit prefactor even if the starting
Laplace estimate has an arbitrary prefactor. -/
lemma necessary (criterion : H1) (decay : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3.H1) : H2 := by
  intro g C order T hn hg hc ho ht hf hs
  have hw := decay g C order T hn hg hc ho ht hf hs
  dsimp only at hw ⊢
  intro w
  obtain ⟨b, M, hb, hM⟩ := hw w
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hb
  have mass := normalized_mass T.theory.energyMomentum
    (OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3.boundedWord_le T.theory w)
  have hz := (criterion Spacetime _ time OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3.ct.measurable
    b 1 hb mass).1.mp ⟨M, hM⟩
  have hz' := (criterion Spacetime _ time OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3.ct.measurable
    (1 / ((k : ℝ)+1)) 1 (by positivity) mass).2.mpr
    (measure_mono_null (t := {p | 0 < time p ∧ time p < b})
      (fun _ hp => ⟨hp.1, hp.2.trans hk⟩) hz)
  refine ⟨k, ?_⟩
  simpa only [reciprocal_rate, one_mul] using hz'

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3.H1 := by
  intro criterion sampled g C order T hn hg hc ho ht hf hs
  have hw := sampled g C order T hn hg hc ho ht hf hs
  dsimp only at hw ⊢
  intro w
  obtain ⟨k, hk⟩ := hw w
  have mass := normalized_mass T.theory.energyMomentum
    (OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3.boundedWord_le T.theory w)
  have hb : 0 < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨laplace, moments⟩ := criterion Spacetime _ time OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3.ct.measurable
    _ 1 hb mass
  have hz := moments.mp (by simpa only [reciprocal_rate, one_mul] using hk)
  obtain ⟨M, hM⟩ := laplace.mpr hz
  exact ⟨_, M, hb, hM⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3_H1_R1
