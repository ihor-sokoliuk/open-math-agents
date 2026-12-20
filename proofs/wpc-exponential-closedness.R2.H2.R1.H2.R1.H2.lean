import OMAReductions.R_wpc_exponential_closedness_R2_H2_R1_H2_R1

/-!
Credit: @ihor-sokoliuk. Majorize the Taylor series of the complex
exponential uniformly on each disk by the real series at its radius.
-/

open Filter Topology

namespace OMA.ExpTaylor

lemma disk (R : ℝ) :
    TendstoUniformlyOn (fun m z => ∑ j ∈ Finset.range m, z ^ j / (j.factorial : ℂ))
      Complex.exp atTop {z : ℂ | ‖z‖ ≤ R} := by
  have sum : Summable (fun j : ℕ => R ^ j / (j.factorial : ℝ)) :=
    NormedSpace.expSeries_div_summable R
  have major (j : ℕ) (z : ℂ) (hz : z ∈ {z : ℂ | ‖z‖ ≤ R}) :
      ‖z ^ j / (j.factorial : ℂ)‖ ≤ R ^ j / (j.factorial : ℝ) := by
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz j)
      (Nat.cast_nonneg _)
  have hx : (fun z : ℂ => ∑' j : ℕ, z ^ j / (j.factorial : ℂ)) = Complex.exp := by
    ext1 z
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp z).tsum_eq
  rw [← hx]
  exact tendstoUniformlyOn_tsum_nat (f := fun j (z : ℂ) => z ^ j / (j.factorial : ℂ))
    sum major

end OMA.ExpTaylor

theorem OMA.solution : OMA.R_wpc_exponential_closedness_R2_H2_R1_H2_R1.H2 := by
  intro u a m hu hm
  have small : ∀ᶠ k in atTop, ‖u k‖ ≤ ‖a‖ + 1 :=
    (hu.norm.eventually (ge_mem_nhds (by linarith : ‖a‖ < ‖a‖ + 1)))
  exact ((OMA.ExpTaylor.disk (‖a‖ + 1)).seq_tendstoUniformlyOn m hm).tendsto_comp
    Complex.continuous_exp.continuousWithinAt (tendsto_nhdsWithin_iff.mpr ⟨hu, small⟩)
