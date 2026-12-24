import OMAReductions.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R2_H2_R1

/-!
# Cauchy control of shifted functions on a smaller disk

Credit: @ihor-sokoliuk

For t = r/(C+1) and z in the closed t-disk, the circle about z of radius
Ct lies in the original closed disk, including the tangency case.
-/

open Metric

namespace ParameterDisk

lemma circle_subset {w z : ℂ} {t C : ℝ} (hz : z ∈ closedBall w t) :
    sphere z (C * t) ⊆ closedBall w ((C + 1) * t) := by
  intro y hy
  rw [mem_sphere] at hy
  rw [mem_closedBall] at hz ⊢
  rw [add_mul, one_mul]
  exact (dist_triangle y z w).trans (add_le_add hy.le hz)

end ParameterDisk

theorem OMA.solution : OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R2_H2_R1.H2 := by
  intro f hf a w r C hr hC hbound z hz
  let t := r / (C + 1)
  have ht : 0 < t := by unfold t; positivity
  have heq : (C + 1) * t = r := mul_div_cancel₀ _ (by positivity)
  have circle : ∀ y ∈ sphere z (C * t), ‖f y - a‖ ≤ C := by
    intro y hy
    apply hbound
    rw [← heq]
    exact ParameterDisk.circle_subset hz hy
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (f := fun v ↦ f v - a) (mul_pos hC ht)
    (hf.sub_const a).diffContOnCl circle
  rw [deriv_sub_const] at h
  refine h.trans_eq ?_
  change C / (C * t) = 1 / t
  field_simp

