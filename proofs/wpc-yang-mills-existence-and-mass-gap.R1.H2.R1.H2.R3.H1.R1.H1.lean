import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3_H1_R1

-- Credit: @ihor-sokoliuk

/-! # Detecting open spectral gaps by sampling powers of bounded kernels

The comparison on a smaller band adapts the set-integral argument in
@ururk's parent reduction (R1.H2.R1.H2.R3, weighted_lower, lines 193–202).
Here the kernel need only be measurable and bounded between zero and one
on the integration domain, and the estimates may be sparse. -/

open MeasureTheory Filter Set
open scoped Topology

namespace OMA.MeasureMoments

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

lemma powers_null {s : Set X} {f : X → ℝ} (hs : MeasurableSet s) (hf : Measurable f)
    (h01 : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1) {a M : ℝ} (ha : 0 < a)
    (h : ∃ᶠ n : ℕ in atTop, (∫ x in s, (f x)^n ∂μ) ≤ M * a^n) :
    μ {x | x ∈ s ∧ a < f x} = 0 := by
  let B := fun c : ℝ => {x | x ∈ s ∧ c < f x}
  have hb (c : ℝ) (hc : a < c) : μ (B c) = 0 := by
    by_contra hm
    have hm' : 0 < μ.real (B c) := ENNReal.toReal_pos hm (measure_ne_top _ _)
    have ht : Tendsto (fun n : ℕ => μ.real (B c) * (c/a)^n) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div ha).mpr hc)).const_mul_atTop hm'
    obtain ⟨n, hn, hgt⟩ := (h.and_eventually (ht.eventually_gt_atTop M)).exists
    rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (pow_pos ha n)] at hgt
    have hsub : B c ⊆ s := fun _ hx => hx.1
    have hmeas : MeasurableSet (B c) := hs.inter (measurableSet_lt measurable_const hf)
    have hi : IntegrableOn (fun x => (f x)^n) s μ := by
      apply (integrable_const (1 : ℝ)).mono' (hf.pow_const n).aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := μ) hs] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (h01 x hx).1 n)]
      exact pow_le_one₀ (h01 x hx).1 (h01 x hx).2
    have low : μ.real (B c) * c^n ≤ (∫ x in s, (f x)^n ∂μ) := by
      rw [← smul_eq_mul, ← setIntegral_const]
      have hnn : 0 ≤ᵐ[μ.restrict s] (fun x => (f x)^n) := by
        filter_upwards [ae_restrict_mem (μ := μ) hs] with x hx
        exact pow_nonneg (h01 x hx).1 n
      refine le_trans (setIntegral_mono_on (integrableOn_const) (hi.mono_set hsub) hmeas ?_)
        (setIntegral_mono_set hi hnn (Eventually.of_forall fun _ hx => hsub hx))
      intro x hx
      exact pow_le_pow_left₀ (ha.trans hc).le (hx.2.le) n
    exact (not_lt.mpr (low.trans hn)) hgt
  have sub : {x | x ∈ s ∧ a < f x} ⊆ ⋃ k : ℕ, B (a + 1 / ((k : ℝ)+1)) := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx.2)
    exact mem_iUnion.mpr ⟨k, hx.1, by linarith⟩
  exact measure_mono_null sub
    (measure_iUnion_null fun k => hb _ (lt_add_of_pos_right _ (by positivity)))

lemma upper {E f : X → ℝ} {b C : ℝ} (hE : Measurable E) (hf : Measurable f)
    (hgap : μ {x | 0 < E x ∧ E x < b} = 0) (h : ∀ x, b ≤ E x → 0 ≤ f x ∧ f x ≤ C) :
    (∫ x in {x | 0 < E x}, f x ∂μ) ≤ μ.real {x | 0 < E x} * C := by
  have hae : ∀ᵐ x ∂μ.restrict {x | 0 < E x}, b ≤ E x := by
    rw [ae_restrict_iff' (measurableSet_lt measurable_const hE), ae_iff]
    simpa only [not_forall, exists_prop, mem_ofPred_eq, not_le] using hgap
  have hi : IntegrableOn f {x | 0 < E x} μ := by
    apply (integrable_const C).mono' hf.aestronglyMeasurable
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (h x hx).1]
    exact (h x hx).2
  rw [← smul_eq_mul, ← setIntegral_const]
  exact integral_mono_ae hi (integrable_const _) (hae.mono fun x hx => (h x hx).2)

end OMA.MeasureMoments

open OMA.MeasureMoments

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3_H1_R1.H1 := by
  intro X _ μ _ E hE b C hb hC
  have hs : MeasurableSet {x | 0 < E x} := measurableSet_lt measurable_const hE
  constructor
  · constructor
    · rintro ⟨M, hM⟩
      have hsample : ∃ᶠ n : ℕ in atTop,
          (∫ x in {x | 0 < E x}, Real.exp (0 - E x)^n ∂μ) ≤ M * Real.exp (-b)^n := by
        apply Eventually.frequently
        apply Eventually.of_forall
        intro n
        simp_rw [← Real.exp_nat_mul]
        rw [show (n : ℝ) * -b = -(b * (n : ℝ)) by ring]
        exact hM n (by positivity)
      have hz := powers_null hs (f := fun x => Real.exp (0 - E x)) (by fun_prop)
        (fun x hx => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
          (sub_nonpos.mpr (le_of_lt hx))⟩) (Real.exp_pos _) hsample
      refine measure_mono_null ?_ hz
      intro x hx
      exact ⟨hx.1, Real.exp_lt_exp.mpr (by rw [zero_sub]; exact neg_lt_neg hx.2)⟩
    · intro hgap
      refine ⟨μ.real {x | 0 < E x}, ?_⟩
      intro t ht
      refine upper hE (by fun_prop) hgap ?_
      intro x hx
      exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr
        (by linarith [mul_le_mul_of_nonneg_left hx ht])⟩
  · constructor
    · intro hsample
      have h01 (x : X) (hx : x ∈ {x | 0 < E x}) :
          0 ≤ (1 + E x)⁻¹ ∧ (1 + E x)⁻¹ ≤ 1 := by
        change 0 < E x at hx
        exact ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right hx.le)⟩
      have hz := powers_null hs (f := fun x => (1 + E x)⁻¹) (by fun_prop)
        h01 (a := (1 + b)⁻¹) (by positivity) hsample
      refine measure_mono_null ?_ hz
      intro x hx
      have hx0 : 0 < E x := hx.1
      exact ⟨hx.1, (inv_lt_inv₀ (by positivity) (by positivity)).mpr
        (add_lt_add_right hx.2 _)⟩
    · intro hgap
      apply Eventually.frequently
      apply Eventually.of_forall
      intro n
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by positivity))
      refine upper hE (by fun_prop) hgap ?_
      intro x hx
      have hx0 := hb.trans_le hx
      exact ⟨by positivity, pow_le_pow_left₀ (by positivity)
        ((inv_le_inv₀ (by positivity) (by positivity)).mpr (add_le_add_right hx _)) n⟩
