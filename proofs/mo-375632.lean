import OMAStatements.S_mo_375632
import Mathlib

/-!
# Analyticity of the complementary-error-function cutoff

Source: https://mathoverflow.net/questions/375632/
At positive magnitude n+1 the round sphere Dirac operator shifted by +1
has signed multiplicity 2n-2(n+2)=-4, using the round two-sphere spectrum
in Christian Bär, J. Math. Soc. Japan 48 (1996), 69–83.
The second example has one unpaired positive eigenvalue +1.
-/

namespace OMA.S_mo_375632

open Filter Set MeasureTheory
open scoped Topology

private theorem imbalance_eq (n : ℕ) : imbalance n = -4 := by
  simp [imbalance]
  ring

private theorem gaussian_integrable :
    Integrable (fun t : ℝ => Real.exp (-(t^2))) := by
  simpa using integrable_exp_neg_mul_sq (b := 1) (by norm_num)

private theorem erfc_pos (x : ℝ) : 0 < erfc x := by
  apply mul_pos (by positivity)
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (fun t : ℝ => (Real.exp_pos (-(t^2))).le))
    gaussian_integrable.integrableOn).mpr
  have he : Function.support (fun t : ℝ => Real.exp (-(t^2))) = univ := by
    ext t
    simp [Function.mem_support]
  rw [he, univ_inter]
  simp

private theorem erfc_antitone : Antitone erfc := by
  intro x y h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact setIntegral_mono_set gaussian_integrable.integrableOn
    (ae_of_all _ (fun t : ℝ => (Real.exp_pos (-(t^2))).le)) (Ioi_subset_Ioi h).eventuallyLE

private theorem erfc_bound (x : ℝ) :
    erfc x ≤ (2 / Real.sqrt Real.pi * Real.exp 1) * Real.exp (-x) := by
  rw [mul_assoc, erfc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_exp_neg_Ioi x, ← integral_const_mul]
  apply integral_mono gaussian_integrable.integrableOn ((integrableOn_exp_neg_Ioi x).const_mul _)
  intro t
  change Real.exp (-(t^2)) ≤ Real.exp 1 * Real.exp (-t)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (t-1/2)]

private theorem summable_tail {β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ℕ => erfc ((n+1 : ℝ) * Real.sqrt β)) := by
  let C := 2 / Real.sqrt Real.pi * Real.exp 1
  have hb := Real.sqrt_pos.mpr hβ
  have hsum := (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hb)).mul_left C
  apply hsum.of_nonneg_of_le (fun i => (erfc_pos _).le)
  intro n
  refine (erfc_bound _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  linarith

private theorem cutoff_diverges : Tendsto cutoff (𝓝[>] (0 : ℝ)) atBot := by
  rw [tendsto_atBot]
  intro b
  obtain ⟨N,hN⟩ := exists_nat_gt ((-b+1)/(4 * erfc 1))
  have hE := erfc_pos 1
  have hlarge := (div_lt_iff₀ (by positivity : 0 < 4 * erfc 1)).mp hN
  have hsmall : ∀ᶠ β : ℝ in 𝓝[>] 0, ((N:ℝ)+1) * Real.sqrt β < 1 := by
    have ht : ContinuousAt (fun β : ℝ => ((N:ℝ)+1) * Real.sqrt β) 0 := by fun_prop
    exact ht.continuousWithinAt.eventually_lt continuousWithinAt_const (by simp)
  filter_upwards [self_mem_nhdsWithin, hsmall] with β hβ hs
  have hβ' : 0 < β := hβ
  have sumlb : (N:ℝ) * erfc 1 ≤ ∑' n : ℕ, erfc ((n+1 : ℝ)*Real.sqrt β) := by
    calc
      (N:ℝ) * erfc 1 = ∑ _i ∈ Finset.range N, erfc 1 := by simp
      _ ≤ ∑ i ∈ Finset.range N, erfc ((i+1 : ℝ)*Real.sqrt β) := by
        apply Finset.sum_le_sum
        intro i hi
        apply erfc_antitone
        have hil : (i:ℝ) ≤ (N:ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le
        exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg β)) hs.le
      _ ≤ _ := (summable_tail hβ').sum_le_tsum _ (fun _ _ => (erfc_pos _).le)
  unfold cutoff
  simp only [imbalance_eq, Int.cast_neg, Int.cast_ofNat, tsum_mul_left]
  linarith

theorem spectral_counterexample :
    (∀ s : ℂ, 2 < s.re →
      continuedEta s = ∑' n : ℕ, (imbalance n : ℂ) / (n+1 : ℂ)^s) ∧
    AnalyticAt ℂ continuedEta 0 ∧ continuedEta 0 = 2 ∧
    (∀ β : ℝ, 0 < β → Summable (fun n : ℕ =>
      (imbalance n : ℝ) * erfc ((n+1 : ℝ) * Real.sqrt β))) ∧
    Tendsto cutoff (𝓝[>] (0 : ℝ)) atBot ∧
    ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f =ᶠ[𝓝[>] 0] cutoff := by
  refine ⟨?_, ?_, ?_, ?_, cutoff_diverges, ?_⟩
  · intro s hs
    rw [continuedEta,zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith : 1<s.re), ← tsum_mul_left]
    apply tsum_congr
    intro n
    simp [imbalance_eq,div_eq_mul_inv]
  · exact analyticAt_const.mul (analyticOn_riemannZeta _ (by simp))
  · norm_num [continuedEta,riemannZeta_zero]
  · intro β hβ
    simpa only [imbalance_eq, Int.cast_neg,Int.cast_ofNat] using (summable_tail hβ).mul_left (-4)
  · rintro ⟨f,hf,hEq⟩
    have hc : Tendsto cutoff (𝓝[>] (0:ℝ)) (𝓝 (f 0)) :=
      hf.continuousAt.continuousWithinAt.congr' hEq
    exact not_tendsto_atBot_of_tendsto_nhds hc cutoff_diverges

end OMA.S_mo_375632


namespace OMA.S_mo_375632
open Filter Set MeasureTheory
open scoped Topology

private theorem erfc_zero : erfc 0 = 1 := by
  have hi := integral_gaussian_Ioi 1
  simp only [neg_one_mul,div_one] at hi
  rw [erfc, hi]
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  field_simp

private theorem erfc_deriv_zero : HasDerivAt erfc (-(2 / Real.sqrt Real.pi)) 0 := by
  let g := fun t : ℝ => Real.exp (-(t^2))
  have hg : Continuous g := by dsimp [g]; fun_prop
  let A := ∫ t in Ioi (0:ℝ), g t
  have eq : erfc = fun x => (2/Real.sqrt Real.pi) * (A - ∫ t in (0:ℝ)..x, g t) := by
    ext x
    have hh := intervalIntegral.integral_Ioi_sub_Ioi'
      (f := g) (a := (0:ℝ)) (b := x) gaussian_integrable.integrableOn gaussian_integrable.integrableOn
    unfold erfc
    congr 1
    change (∫ t in Ioi x, g t) = A - ∫ t in (0:ℝ)..x, g t
    dsimp [A]
    linarith
  rw [eq]
  convert! ((hg.integral_hasStrictDerivAt 0 0).hasDerivAt.const_sub A).const_mul
    (2/Real.sqrt Real.pi) using 1
  simp [g]

/-- A single unpaired eigenvalue +1 has both regularizations equal to one
in the limit, while its cutoff has no real-analytic extension at zero. -/
theorem matching_but_nonanalytic :
    Tendsto (fun β => erfc (Real.sqrt β)) (𝓝[>] (0:ℝ)) (𝓝 1) ∧
    ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f =ᶠ[𝓝[>] 0] fun β => erfc (Real.sqrt β) := by
  have hcont : Tendsto (fun β => erfc (Real.sqrt β)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have ht : ContinuousAt (fun β => erfc (Real.sqrt β)) 0 :=
      (show ContinuousAt erfc (Real.sqrt 0) by simpa using erfc_deriv_zero.continuousAt).comp Real.continuous_sqrt.continuousAt
    simpa [erfc_zero] using (ht.continuousWithinAt (s := Ioi 0)).tendsto
  refine ⟨hcont, ?_⟩
  rintro ⟨f,hf,he⟩
  have f0 : f 0 = 1 := tendsto_nhds_unique hf.continuousAt.continuousWithinAt
    (hcont.congr' he.symm)
  have hsq : Tendsto (fun x : ℝ => x^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using ((continuous_pow 2).continuousAt.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sq_pos_of_pos (show 0 < x from hx)
  have he' : erfc =ᶠ[𝓝[>] 0] fun x => f (x^2) := by
    filter_upwards [hsq.eventually he, self_mem_nhdsWithin] with x hx hx'
    simpa [Real.sqrt_sq (show 0≤x from le_of_lt hx')] using hx.symm
  have hfd : HasDerivAt (fun x => f (x^2)) 0 0 := by
    have hd : HasDerivAt f (deriv f 0) ((0:ℝ)^2) := by simpa using hf.differentiableAt.hasDerivAt
    simpa [Function.comp_def] using hd.comp (h := fun x : ℝ => x^2) (0:ℝ) (hasDerivAt_pow 2 (0:ℝ))
  have hzero := hfd.hasDerivWithinAt.congr_of_eventuallyEq he' (by simp [erfc_zero,f0])
  have kk := hzero.derivWithin (uniqueDiffWithinAt_Ioi 0)
  rw [erfc_deriv_zero.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)] at kk
  have hh := Real.sqrt_pos.mpr Real.pi_pos
  have : 0 < 2 / Real.sqrt Real.pi := by positivity
  linarith

end OMA.S_mo_375632




theorem OMA.solution : type_of% @OMA.S_mo_375632.main :=
  ⟨OMA.S_mo_375632.spectral_counterexample, OMA.S_mo_375632.matching_but_nonanalytic⟩
