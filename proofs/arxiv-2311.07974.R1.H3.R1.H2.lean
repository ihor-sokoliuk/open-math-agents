import OMAReductions.R_arxiv_2311_07974_R1_H3_R1

/-!
# Order reversal on a cut knot

Credit: @ihor-sokoliuk

On the compact period endpoints are identified, so the inverse is
continuous away from their common image. A nonidentity involution of
an open interval cannot preserve order.
-/

open OMA.S_arxiv_2311_07974 OMA.R_arxiv_2311_07974_R1_H3_R1 Set

namespace CircleCut

lemma turn_continuous : Continuous halfTurn := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [halfTurn] <;> fun_prop

/-- The whole image of a knot cannot lie on the axis. Two antipodal
points have equal first coordinate by the intermediate value theorem. -/
lemma not_axis {J : Curve} (hj : IsKnot J) : ¬ ∀ t, halfTurn (J t) = J t := by
  intro axis
  let h := fun t ↦ J t 0
  have hc : Continuous h := (continuous_apply 0).comp hj.2.1.continuous
  let u := turn / 2
  have hu : 0 < u := half_pos period_pos
  have hut : u < turn := half_lt_self period_pos
  have hflip : h (u + u) = h 0 := by
    change J (turn / 2 + turn / 2) 0 = J 0 0
    rw [add_halves]
    simpa using congrFun (hj.1 0) 0
  have hc' : Continuous (fun t ↦ h (t + u)) := hc.comp (continuous_id.add continuous_const)
  have he : ∃ t, h t = h (t + u) := by
    rcases le_total (h 0) (h u) with hle | hle
    · exact intermediate_value_univ₂ (a := 0) (b := u) hc hc'
        (by simpa) (by simpa [hflip])
    · exact intermediate_value_univ₂ (a := u) (b := 0) hc hc'
        (by simpa [hflip]) (by simpa)
  obtain ⟨t, eq⟩ := he
  have same : J t = J (t + u) := by
    funext i
    have h1 := congrFun (axis t) i
    have h2 := congrFun (axis (t + u)) i
    fin_cases i
    · exact eq
    · simp [halfTurn] at h1 h2
      change J t 1 = J (t + u) 1
      linarith
    · simp [halfTurn] at h1 h2
      change J t 2 = J (t + u) 2
      linarith
  have heq := one_period hj t (left_mem_Ico.mpr (by linarith : t < t + turn))
    (show t + u ∈ Ico t (t + turn) from ⟨by linarith, by linarith⟩) same
  linarith

/-- The inverse is continuous along any continuous map into the
punctured image. Excluding the image of a closed subset of a compact
period avoids assuming the punctured interval is compact. -/
lemma lift_continuous {J : Curve} (hj : IsKnot J) {a : ℝ} {f : ℝ → ℝ}
    (lift : ∀ t ∈ Ioo a (a + turn), f t ∈ Ioo a (a + turn) ∧
      J (f t) = halfTurn (J t)) : ContinuousOn f (Ioo a (a + turn)) := by
  rw [continuousOn_iff]
  intro t ht V hv hvt
  let D := Icc a (a + turn) ∩ Vᶜ
  have hclosed : IsClosed (J '' D) :=
    ((isCompact_Icc.inter_right hv.isClosed_compl).image hj.2.1.continuous).isClosed
  refine ⟨(halfTurn ∘ J) ⁻¹' (J '' D)ᶜ,
    hclosed.isOpen_compl.preimage (turn_continuous.comp hj.2.1.continuous), ?_, ?_⟩
  · rintro ⟨x, ⟨⟨hx, hxt⟩, hmiss⟩, he⟩
    have hft := (lift t ht).1
    have eq : J x = J (f t) := he.trans (lift t ht).2.symm
    rcases hxt.eq_or_lt with endpt | hlt
    · rw [endpt, hj.1 a] at eq
      have := one_period hj a (left_mem_Ico.mpr (by linarith [period_pos]))
        ⟨hft.1.le, hft.2⟩ eq
      exact hft.1.ne this
    · have e := one_period hj a ⟨hx, hlt⟩ ⟨hft.1.le, hft.2⟩ eq
      exact hmiss (e.symm ▸ hvt)
  · rintro x ⟨hx, hxin⟩
    by_contra hout
    obtain ⟨hfx, eq⟩ := lift x hxin
    exact hx ⟨f x, ⟨⟨hfx.1.le, hfx.2.le⟩, hout⟩, eq⟩

lemma action {J : Curve} (hj : IsKnot J) {a : ℝ} (ha : halfTurn (J a) = J a)
    (stable : halfTurn '' range J = range J) :
    ∀ t ∈ Ioo a (a + turn), ∃ s ∈ Ioo a (a + turn), J s = halfTurn (J t) := by
  intro t ht
  have hm : halfTurn (J t) ∈ range J := by
    rw [← stable]
    exact mem_image_of_mem _ (mem_range_self _)
  obtain ⟨x, hx⟩ := hm
  obtain ⟨s, hs, e⟩ := hj.1.exists_mem_Ico period_pos x a
  have eq := e.symm.trans hx
  refine ⟨s, ⟨hs.1.lt_of_ne ?_, hs.2⟩, eq⟩
  intro bad
  have hfun := congrArg halfTurn eq
  rw [← bad, ha, twice] at hfun
  exact ht.1.ne (one_period hj a (left_mem_Ico.mpr (by linarith [period_pos]))
    ⟨ht.1.le, ht.2⟩ hfun)

end CircleCut

theorem OMA.solution : OMA.R_arxiv_2311_07974_R1_H3_R1.H2 := by
  intro J hj a ha stable
  choose! f hf using CircleCut.action hj ha stable
  have cont := CircleCut.lift_continuous hj hf
  have inv (t) (ht : t ∈ Ioo a (a + turn)) : f (f t) = t := by
    obtain ⟨hft, eq⟩ := hf t ht
    obtain ⟨hfft, eq'⟩ := hf _ hft
    rw [eq, twice] at eq'
    exact one_period hj a ⟨hfft.1.le, hfft.2⟩ ⟨ht.1.le, ht.2⟩ eq'
  have inj : InjOn f (Ioo a (a + turn)) := by
    intro x hx y hy he
    exact (inv x hx).symm.trans ((congrArg f he).trans (inv y hy))
  refine ⟨f, cont, ?_, fun t ht ↦ ⟨(hf t ht).1, inv t ht, (hf t ht).2⟩⟩
  rcases cont.strictMonoOn_of_injOn_Ioo (by linarith [period_pos]) inj with mono | anti
  · exfalso
    apply CircleCut.not_axis hj
    intro t
    obtain ⟨s, hs, he⟩ := hj.1.exists_mem_Ico period_pos t a
    rw [he]
    rcases hs.1.eq_or_lt with h | h
    · rwa [← h]
    have hi : s ∈ Ioo a (a + turn) := ⟨h, hs.2⟩
    obtain ⟨hfs, eq⟩ := hf s hi
    have e : f s = s := by
      rcases lt_trichotomy (f s) s with hlt | eq' | hgt
      · have := mono hfs hi hlt
        rw [inv s hi] at this
        exact (this.asymm hlt).elim
      · exact eq'
      · have := mono hi hfs hgt
        rw [inv s hi] at this
        exact (this.asymm hgt).elim
    rw [e] at eq
    exact eq.symm
  · exact anti

