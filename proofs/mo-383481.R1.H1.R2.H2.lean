import OMAReductions.R_mo_383481_R1_H1_R2

/-!
Credit: @ihor-sokoliuk. Recover the probabilities of rational closed
half-lines by dominated convergence. The ramp equals one at its left
endpoint, so atoms at rational cut points are included.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace OMA.RationalRamps

lemma recover (μ : ProbabilityMeasure ℝ) (q : ℚ) :
    Tendsto (fun k : ℕ =>
      ∫ x, max 0 (min 1 (1 - (k : ℝ)*(x - (q : ℝ)))) ∂(μ : Measure ℝ))
      atTop (𝓝 ((μ : Measure ℝ).real (Iic (q : ℝ)))) := by
  rw [← integral_indicator_one measurableSet_Iic]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · intro k
    exact (show Continuous (fun x : ℝ =>
      max 0 (min 1 (1 - (k : ℝ)*(x - (q : ℝ))))) by fun_prop).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  · apply ae_of_all
    intro x
    by_cases h : x ≤ (q : ℝ)
    · rw [indicator_of_mem (mem_Iic.mpr h), Pi.one_apply]
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun k => by
        have le : 1 ≤ 1 - (k : ℝ)*(x - q) := by
          have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (sub_nonpos.mpr h)
          linarith
        simp only [min_eq_left le, max_eq_right zero_le_one]
    · rw [indicator_of_notMem (mt mem_Iic.mp h)]
      have pos : 0 < x - (q : ℝ) := sub_pos.mpr (lt_of_not_ge h)
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop (1 / (x - (q : ℝ))))] with k hk
      have low := (div_le_iff₀ pos).mp hk
      exact (max_eq_left (le_trans (min_le_right _ _) (sub_nonpos.mpr low))).symm

end OMA.RationalRamps

theorem OMA.solution : OMA.R_mo_383481_R1_H1_R2.H2 := by
  intro μ ν tests
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans
    Real.borel_eq_generateFrom_Iic_rat) Real.isPiSystem_Iic_rat ?_ (by simp)
  intro S hS
  obtain ⟨q, hq⟩ := mem_iUnion.mp hS
  obtain rfl := mem_singleton_iff.mp hq
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have h := OMA.RationalRamps.recover μ q
  simp_rw [tests q] at h
  exact tendsto_nhds_unique h (OMA.RationalRamps.recover ν q)
