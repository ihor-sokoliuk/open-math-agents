import OMAReductions.R_DirichletCharacter_simple_prop_lt_R2_H2_R1

-- Credit: @ihor-sokoliuk
/-!
# Finite sampling on the critical line

Use analyticity in the upper half-plane for all characters. The pole of
the trivial character at 1 is outside the open set. For related finiteness
statements see reductions/DirichletCharacter.distinct_prop_lt.R1.lean and
reductions/DirichletCharacter.distinct_prop_one_hundred.R1.lean.
-/

open ZetaZeros Filter Set
open scoped Classical

private theorem upper_analytic {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :
    AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 0 < z.im} := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_)
    (isOpen_lt continuous_const Complex.continuous_im)
  apply DifferentiableAt.differentiableWithinAt
  apply χ.differentiableAt_LFunction
  left
  intro he
  subst z
  simp at hz

private theorem strip_finite {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    {T : ℝ} (hT : 0 < T) :
    (nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T)).Finite := by
  let f := DirichletCharacter.LFunction χ
  let U := {z : ℂ | 0 < z.im}
  have hn : ∀ᶠ z in codiscreteWithin U, f z ≠ 0 := by
    refine ((upper_analytic χ).eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_halfSpace_im_gt 0).isPreconnected).resolve_left ?_
    intro h
    have hz : (2 : ℂ) + Complex.I ∈ U := by simp [U]
    have hne : (2 : ℂ) + Complex.I ≠ 1 := by
      intro he
      have := congrArg Complex.im he
      simp at this
    exact χ.LFunction_ne_zero_of_one_le_re (.inr hne) (by norm_num) (h hz)
  let K := (fun w : ℝ × ℝ => (w.1 : ℂ) + w.2 * Complex.I) ''
    (Icc (0 : ℝ) 1 ×ˢ Icc T (2 * T))
  have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hsub : K ⊆ U := by
    rintro _ ⟨⟨x, y⟩, ⟨_, hy⟩, rfl⟩
    simpa [U] using hT.trans_le hy.1
  have hex : {z | f z ≠ 0} ∈ codiscreteWithin K :=
    Filter.codiscreteWithin_mono hsub hn
  refine (hk.finite_sdiff_of_mem_codiscreteWithin hex).subset ?_
  rintro z ⟨hz, h0, h1, hl, hu⟩
  refine ⟨⟨(z.re, z.im), ⟨⟨h0.le, h1.le⟩, hl.le, hu⟩, ?_⟩, fun h => h hz⟩
  exact Complex.re_add_im z

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_lt_R2_H2_R1.H1 := by
  intro M _ χ T hT f
  let S := {z ∈ nontrivialZeros f T (2 * T) | z.re = 1 / 2}
  have hs : S.Finite := (strip_finite χ hT).subset (fun _ h => h.1)
  let Z := hs.toFinset
  have hZ : (↑Z : Set ℂ) = S := hs.coe_toFinset
  refine ⟨Z, hZ, ?_⟩
  have eq : (↑(Z.filter (fun z => deriv f z ≠ 0)) : Set ℂ) =
      {z ∈ nontrivialZeros f T (2 * T) | z.re = 1 / 2 ∧ analyticOrderAt f z = 1} := by
    ext z
    rw [Finset.mem_coe, Finset.mem_filter, ← Finset.mem_coe, hZ]
    change (z ∈ nontrivialZeros f T (2 * T) ∧ z.re = 1 / 2) ∧ deriv f z ≠ 0 ↔ _
    by_cases hz : z ∈ nontrivialZeros f T (2 * T)
    · have ha : AnalyticAt ℂ f z := upper_analytic χ z (hT.trans hz.2.2.2.1)
      have horder : analyticOrderAt f z = 1 ↔ deriv f z ≠ 0 := by
        simpa using (analyticOrderAt_deriv_eq_iff (n := 0) ha hz.1).trans
          ha.deriv.analyticOrderAt_eq_zero
      simp [hz, horder]
    · simp [hz]
  rw [← Set.ncard_coe_finset, eq]
  rfl
