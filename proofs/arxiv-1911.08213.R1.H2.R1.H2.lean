import OMAReductions.R_arxiv_1911_08213_R1_H2_R1

/-!
# Radial homeomorphism of the unit fiber with a positive phase page

Credit: @ihor-sokoliuk

Scale the fiber to norm one. On the page, scale by the reciprocal of the
positive real mth root of the norm of the value. No choice of a complex
root or branch is involved.
-/

namespace RadialPage

lemma root_cancel {r : ℝ} {m : ℕ} (hr : 0 < r) (hm : 0 < m) :
    ((r ^ ((m : ℝ)⁻¹))⁻¹) ^ m * r = 1 := by
  rw [inv_pow, Real.rpow_inv_natCast_pow hr.le hm.ne', inv_mul_cancel₀ hr.ne']

lemma norm_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℝ} (hr : 0 ≤ r) (x : E) : ‖(r : ℂ) • x‖ = r * ‖x‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]

end RadialPage

theorem OMA.solution : OMA.R_arxiv_1911_08213_R1_H2_R1.H2 := by
  intro E _ _ h m hm hc hs
  let X := {x : E // h x = 1}
  let Y := {x : E // ‖x‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧ h x = (r : ℂ)}
  have hzero : h 0 = 0 := by
    simpa [zero_pow hm.ne'] using hs 0 le_rfl 0
  have x_pos (x : X) : 0 < ‖x.1‖ := by
    refine norm_pos_iff.mpr ?_
    intro he
    have hx := x.2
    rw [he, hzero] at hx
    exact zero_ne_one hx
  have y_pos (y : Y) : 0 < ‖h y.1‖ := by
    obtain ⟨r, hr, hy⟩ := y.2.2
    rw [hy, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact hr
  let t (y : Y) := (‖h y.1‖ ^ ((m : ℝ)⁻¹))⁻¹
  have t_pos (y : Y) : 0 < t y := inv_pos.mpr (Real.rpow_pos_of_pos (y_pos y) _)
  have phase (x : X) :
      h (((‖x.1‖⁻¹ : ℝ) : ℂ) • x.1) = ((‖x.1‖⁻¹ ^ m : ℝ) : ℂ) := by
    rw [hs _ (inv_pos.mpr (x_pos x)).le, x.2, mul_one, Complex.ofReal_pow]
  let f : X → Y := fun x ↦
    ⟨((‖x.1‖⁻¹ : ℝ) : ℂ) • x.1, by
      rw [RadialPage.norm_scale (inv_pos.mpr (x_pos x)).le, inv_mul_cancel₀ (x_pos x).ne'],
      ‖x.1‖⁻¹ ^ m, pow_pos (inv_pos.mpr (x_pos x)) m, phase x⟩
  let g : Y → X := fun y ↦ ⟨(t y : ℂ) • y.1, by
    obtain ⟨r, hr, hy⟩ := y.2.2
    rw [hs _ (t_pos y).le, hy, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    unfold t
    rw [hy, Complex.norm_real, Real.norm_of_nonneg hr.le, RadialPage.root_cancel hr hm,
      Complex.ofReal_one]⟩
  have hleft (x : X) : g (f x) = x := by
    have ht : t (f x) = ‖x.1‖ := by
      change (‖h (((‖x.1‖⁻¹ : ℝ) : ℂ) • x.1)‖ ^ ((m : ℝ)⁻¹))⁻¹ = _
      have hi := (inv_pos.mpr (x_pos x)).le
      rw [phase, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hi m),
        Real.pow_rpow_inv_natCast hi hm.ne', inv_inv]
    apply Subtype.ext
    change (t (f x) : ℂ) • (((‖x.1‖⁻¹ : ℝ) : ℂ) • x.1) = x.1
    rw [ht, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (x_pos x).ne',
      Complex.ofReal_one, one_smul]
  have hright (y : Y) : f (g y) = y := by
    apply Subtype.ext
    change ((‖(t y : ℂ) • y.1‖⁻¹ : ℝ) : ℂ) • ((t y : ℂ) • y.1) = y.1
    rw [RadialPage.norm_scale (t_pos y).le, y.2.1, mul_one, smul_smul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ (t_pos y).ne', Complex.ofReal_one, one_smul]
  have hf : Continuous f := by
    have hv : Continuous (fun x : X ↦ x.1) := continuous_subtype_val
    have hi := hv.norm.inv₀ (fun x ↦ (x_pos x).ne')
    exact ((Complex.continuous_ofReal.comp hi).smul hv).subtype_mk _
  have hg : Continuous g := by
    have hv : Continuous (fun y : Y ↦ y.1) := continuous_subtype_val
    have hr : Continuous (fun y : Y ↦ ‖h y.1‖ ^ ((m : ℝ)⁻¹)) :=
      (hc.comp hv).norm.rpow_const (fun y ↦ Or.inl (y_pos y).ne')
    have ht : Continuous t :=
      hr.inv₀ fun y ↦ (Real.rpow_pos_of_pos (y_pos y) _).ne'
    exact ((Complex.continuous_ofReal.comp ht).smul hv).subtype_mk _
  exact ⟨⟨⟨f, g, hleft, hright⟩, hf, hg⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

