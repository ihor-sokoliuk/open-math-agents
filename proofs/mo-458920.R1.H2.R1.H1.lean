import OMAReductions.R_mo_458920_R1_H2_R1

-- Credit: @ihor-sokoliuk

open OMA.S_mo_458920 (Plane direction)
open scoped RealInnerProductSpace

private theorem length_derivative {γ : ℝ → Plane} {t : ℝ}
    (hg : DifferentiableAt ℝ γ t) (x : Plane) (h : x ≠ γ t) :
    HasDerivAt (fun s => dist x (γ s)) ⟪direction x (γ t),deriv γ t⟫ t := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm)
  have hs : HasDerivAt (fun s => ‖γ s - x‖ ^ 2)
      (2 * ⟪γ t - x,deriv γ t⟫) t := (hg.hasDerivAt.sub_const x).norm_sq
  have hd := hs.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hd
  have he : ⟪direction x (γ t),deriv γ t⟫ =
      2 * ⟪γ t - x,deriv γ t⟫ / (2 * ‖γ t - x‖) := by
    rw [direction,real_inner_smul_left]
    field_simp
  rw [he]
  simpa only [dist_eq_norm, norm_sub_rev x] using hd

theorem OMA.solution : OMA.R_mo_458920_R1_H2_R1.H1 := by
  intro γ t x z hg hx hz
  have ha := length_derivative hg x hx
  have hb := length_derivative hg z hz.symm
  have he : direction z (γ t) = -direction (γ t) z := by
    rw [direction,direction,norm_sub_rev z,← smul_neg,neg_sub]
  rw [he,inner_neg_left] at hb
  have h := (ha.add hb).deriv
  simpa only [dist_comm z,sub_eq_add_neg] using! h
