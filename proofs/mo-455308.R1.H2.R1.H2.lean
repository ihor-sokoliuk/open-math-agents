import OMAReductions.R_mo_455308_R1_H2_R1

/-!
# Continuous partial derivatives on an arbitrary spatial set

Credit: @ihor-sokoliuk

The mean value estimate runs only in the convex time coordinate.
-/

open Set Filter
open scoped ContDiff Topology

namespace JointPartial

variable {E : Type} [NormedAddCommGroup E]
  {s : Set E} {T : Set ℝ} {v τ : E × ℝ → ℝ}

/-- The linear approximation in time at z works uniformly on nearby
vertical segments, including time endpoints belonging to T. -/
lemma vertical (ht : Convex ℝ T) {z : E × ℝ} (hz : z ∈ s ×ˢ T)
    (dt : ∀ w ∈ s ×ˢ T, HasDerivWithinAt (fun t => v (w.1,t)) (τ w) T w.2)
    (hc : ContinuousWithinAt τ (s ×ˢ T) z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝[s ×ˢ T] z,
      ‖v w - τ z * w.2 - (v (w.1,z.2) - τ z * z.2)‖ ≤ ε * ‖w - z‖ := by
  obtain ⟨δ, hδ, he⟩ := Metric.continuousWithinAt_iff.mp hc ε hε
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hδ)] with w hw hwδ
  have hw' := max_lt_iff.mp (show max (dist w.1 z.1) (dist w.2 z.2) < δ from hwδ)
  let I := T ∩ Metric.ball z.2 δ
  have hi : Convex ℝ I := ht.inter (convex_ball _ _)
  have hv : ∀ t ∈ I, HasDerivWithinAt (fun u => v (w.1,u) - τ z * u)
      (τ (w.1,t) - τ z) I t := by
    intro t hti
    have h1 := (dt (w.1,t) ⟨hw.1, hti.1⟩).mono (show I ⊆ T from inter_subset_left)
    simpa only [mul_one, id_eq] using! h1.sub ((hasDerivWithinAt_id t I).const_mul (τ z))
  have hb : ∀ t ∈ I, ‖τ (w.1,t) - τ z‖ ≤ ε := by
    intro t hti
    rw [← dist_eq_norm]
    exact (he (show (w.1,t) ∈ s ×ˢ T from ⟨hw.1, hti.1⟩) (max_lt hw'.1 hti.2)).le
  have hzI : z.2 ∈ I := ⟨hz.2, Metric.mem_ball_self hδ⟩
  have hwI : w.2 ∈ I := ⟨hw.2, hw'.2⟩
  refine (hi.norm_image_sub_le_of_norm_hasDerivWithin_le hv hb hzI hwI).trans ?_
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le

/-- No spatial convexity, interior or uniqueness assumption is needed. -/
lemma joint [NormedSpace ℝ E] (ht : Convex ℝ T) {z : E × ℝ} (hz : z ∈ s ×ˢ T)
    {g : E →L[ℝ] ℝ} (dx : HasFDerivWithinAt (fun x => v (x,z.2)) g s z.1)
    (dt : ∀ w ∈ s ×ˢ T, HasDerivWithinAt (fun t => v (w.1,t)) (τ w) T w.2)
    (hc : ContinuousWithinAt τ (s ×ˢ T) z) :
    HasFDerivWithinAt v (g.comp (ContinuousLinearMap.fst ℝ E ℝ) +
      τ z • ContinuousLinearMap.snd ℝ E ℝ) (s ×ˢ T) z := by
  have hh : HasFDerivWithinAt (fun w => v (w.1,z.2))
      (g.comp (ContinuousLinearMap.fst ℝ E ℝ)) (s ×ˢ T) z :=
    dx.comp z hasFDerivWithinAt_fst (fun _ hw => hw.1)
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hh ⊢
  intro ε hε
  filter_upwards [hh (half_pos hε), vertical ht hz dt hc (half_pos hε)] with w h₁ h₂
  change ‖v (w.1,z.2) - v (z.1,z.2) - g (w.1 - z.1)‖ ≤ ε / 2 * ‖w - z‖ at h₁
  change ‖v w - v z - (g (w.1 - z.1) + τ z * (w.2 - z.2))‖ ≤ ε * ‖w - z‖
  rw [show v w - v z - (g (w.1 - z.1) + τ z * (w.2 - z.2)) =
    (v (w.1,z.2) - v (z.1,z.2) - g (w.1 - z.1)) +
    (v w - τ z * w.2 - (v (w.1,z.2) - τ z * z.2)) by rw [Prod.mk.eta]; ring]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (by linarith))

end JointPartial

theorem OMA.solution : OMA.R_mo_455308_R1_H2_R1.H2 := by
  intro E _ _ s T ht v g τ m hd hg hτ
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  intro z hz
  refine ⟨s ×ˢ T, by rw [insert_eq_of_mem hz]; exact self_mem_nhdsWithin,
    by simp, fun w => (g w).comp (ContinuousLinearMap.fst ℝ E ℝ) +
      τ w • ContinuousLinearMap.snd ℝ E ℝ, ?_, ?_⟩
  · intro w hw
    exact JointPartial.joint ht hw (hd w hw).1 (fun y hy => (hd y hy).2) (hτ.continuousOn w hw)
  · exact (hg.clm_comp contDiffOn_const).add (hτ.smul contDiffOn_const)

