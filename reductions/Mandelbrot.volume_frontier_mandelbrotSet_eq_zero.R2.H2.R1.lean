import OMAReductions.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R2
import Mathlib

/-!
# Bounded first escapes on disks near the Mandelbrot frontier

Credit: @ihor-sokoliuk

The remaining dynamical condition uses the first crossing of 3 and a
uniform bound of 13 on that single parameter polynomial. A shifted
Cauchy estimate gives derivative control after shrinking the radius.
Conversely a convex mean-value bound controls oscillation, and a growing
norm gap rules out any value above 13 at the first crossing.
-/

namespace OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R2_H2_R1

open Filter Metric Set Topology Mandelbrot

-- Credit: @zxcipo753 for param_diff and boundary_bound.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8bbdd1184dc72bd9293e5e430807b5a76ff4b992/reductions/Mandelbrot.volume_frontier_mandelbrotSet_eq_zero.R2.lean
open OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R2 (param_diff boundary_bound)

/-- Only the frontier is relevant. The disk estimate uses no derivatives
and the index is determined by the center. -/
def H1 : Prop :=
  ∀ c ∈ frontier mandelbrotSet,
    (∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ^ 2 < ‖(fun z => z ^ 2 + c)^[n] 0‖) →
    ∃ K : ℕ, ∃ᶠ r : ℝ in 𝓝[>] 0, ∃ w : ℂ, dist c w ≤ K * r ∧
      ((∀ y ∈ ball w (2 * r), ∀ j : ℕ, ‖(fun z => z ^ 2 + y)^[j] 0‖ ≤ 2) ∨
        ∃ j : ℕ, 3 < ‖(fun z => z ^ 2 + w)^[j] 0‖ ∧
          (∀ i < j, ‖(fun z => z ^ 2 + w)^[i] 0‖ ≤ 3) ∧
          ∀ y ∈ closedBall w r, ‖(fun z => z ^ 2 + y)^[j] 0‖ ≤ 13)

/-- The shifted Cauchy estimate with the interior radius and target
derivative bound normalized to be reciprocals. -/
def H2 : Prop :=
  ∀ (f : ℂ → ℂ), Differentiable ℂ f → ∀ (a w : ℂ) (r C : ℝ), 0 < r → 0 < C →
    (∀ y ∈ closedBall w r, ‖f y - a‖ ≤ C) →
    ∀ z ∈ closedBall w (r / (C + 1)), ‖deriv f z‖ ≤ 1 / (r / (C + 1))

/-- A derivative bound on the closed disk bounds the oscillation
from its center, with no loss in the radius. -/
lemma centered {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r) {w : ℂ}
    (hd : ∀ z ∈ closedBall w r, ‖deriv f z‖ ≤ 1 / r) :
    ∀ y ∈ closedBall w r, ‖f y - f w‖ ≤ 1 := by
  intro y hy
  have h := (convex_closedBall w r).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ hf z) hd (mem_closedBall_self hr.le) hy
  have hy' : ‖y - w‖ ≤ r := by rw [← dist_eq_norm]; exact hy
  exact (h.trans (mul_le_mul_of_nonneg_left hy' (by positivity))).trans_eq
    (div_mul_cancel₀ _ hr.ne')

/-- In the reverse direction Cauchy's estimate applied to f - f(w)
costs only a factor two in radius. -/
lemma centered_deriv (est : H2) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) {w : ℂ}
    (osc : ∀ y ∈ closedBall w r, ‖f y - f w‖ ≤ 1) :
    ∀ z ∈ closedBall w (r / 2), ‖deriv f z‖ ≤ 1 / (r / 2) := by
  simpa only [one_add_one_eq_two] using est f hf (f w) w r 1 hr one_pos osc

/-- Once the center has crossed 3, a norm gap greater than one
persists under simultaneous iteration, even for distinct parameters. -/
lemma grow_gap {x v w y : ℂ} (hw : ‖w‖ ≤ 3) (hy : ‖y‖ ≤ 3)
    (hx : 3 < ‖x‖) (hv : ‖x‖ + 1 < ‖v‖) :
    3 < ‖x ^ 2 + w‖ ∧ ‖x ^ 2 + w‖ + 1 < ‖v ^ 2 + y‖ := by
  have lower (u a : ℂ) : ‖u‖ ^ 2 - ‖a‖ ≤ ‖u ^ 2 + a‖ := by
    rw [← norm_pow]
    simpa only [norm_neg, sub_neg_eq_add] using norm_sub_norm_le (u ^ 2) (-a)
  have upper := norm_add_le (x ^ 2) w
  rw [norm_pow] at upper
  have gap : (‖x‖ + 1) ^ 2 < ‖v‖ ^ 2 := by gcongr
  constructor
  · nlinarith [lower x w]
  · nlinarith [lower v y]

/-- Pass from any escaping time with small oscillation to the least
crossing time. The bound 13 consists of 3² + 3 at the center and one
unit of possible excess at a second point. -/
lemma first_cross {j : ℕ} {w : ℂ} (hw : ‖w‖ ≤ 3)
    (hj : 3 < ‖(fun z => z ^ 2 + w)^[j] 0‖) :
    ∃ m : ℕ, 3 < ‖(fun z => z ^ 2 + w)^[m] 0‖ ∧
      (∀ i < m, ‖(fun z => z ^ 2 + w)^[i] 0‖ ≤ 3) ∧
      ∀ y : ℂ, ‖y‖ ≤ 3 →
        ‖(fun v => v ^ 2 + y)^[j] 0 - (fun v => v ^ 2 + w)^[j] 0‖ ≤ 1 →
        ‖(fun v => v ^ 2 + y)^[m] 0‖ ≤ 13 := by
  classical
  have ex : ∃ i : ℕ, 3 < ‖(fun z => z ^ 2 + w)^[i] 0‖ := ⟨j, hj⟩
  let m := Nat.find ex
  have hm : 3 < ‖(fun z => z ^ 2 + w)^[m] 0‖ := Nat.find_spec ex
  have least : ∀ i < m, ‖(fun z => z ^ 2 + w)^[i] 0‖ ≤ 3 :=
    fun _ h ↦ le_of_not_gt (Nat.find_min ex h)
  have bound : ‖(fun z => z ^ 2 + w)^[m] 0‖ ≤ 12 := by
    cases he : m with
    | zero => simp
    | succ n =>
      rw [Function.iterate_succ_apply']
      have h := least n (by rw [he]; omega)
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow]
      nlinarith [norm_nonneg ((fun z => z ^ 2 + w)^[n] 0)]
  refine ⟨m, hm, least, ?_⟩
  intro y hy hosc
  by_contra! bad
  have grow (n : ℕ) (hn : m ≤ n) : 3 < ‖(fun z => z ^ 2 + w)^[n] 0‖ ∧
      ‖(fun z => z ^ 2 + w)^[n] 0‖ + 1 < ‖(fun z => z ^ 2 + y)^[n] 0‖ := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨hm, by linarith⟩
    | succ n _ ih =>
      simp only [Function.iterate_succ_apply']
      exact grow_gap hw hy ih.1 ih.2
  have gap := (grow j (Nat.find_min' ex hj)).2
  linarith [norm_sub_norm_le ((fun z => z ^ 2 + y)^[j] 0)
    ((fun z => z ^ 2 + w)^[j] 0)]

/-- A bound on the parameter throughout all sufficiently small moving
disks of fixed aperture, used only when moving back to the first index. -/
lemma near_parameter {c : ℂ} (hc : c ∈ frontier mandelbrotSet) (K : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ w : ℂ, dist c w ≤ K * r →
      ‖w‖ ≤ 3 ∧ ∀ y ∈ closedBall w r, ‖y‖ ≤ 3 := by
  have hc' : ‖c‖ ≤ 2 := by simpa using boundary_bound hc 1
  have sm : ∀ᶠ r : ℝ in 𝓝[>] 0, (K : ℝ) * r + r < 1 := by
    have h : Continuous (fun r : ℝ ↦ (K : ℝ) * r + r) := by fun_prop
    exact (h.continuousWithinAt.tendsto).eventually (gt_mem_nhds (by simp))
  filter_upwards [sm, eventually_mem_nhdsWithin] with r hr hpos
  change 0 < r at hpos
  intro w hw
  rw [dist_comm] at hw
  have hw' := norm_le_norm_add_const_of_dist_le hw
  refine ⟨by linarith, ?_⟩
  intro y hy
  linarith [norm_le_of_mem_closedBall hy]

lemma to_oscillation (disks : OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R2.H2) :
    ∀ c ∈ frontier mandelbrotSet,
    (∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ^ 2 < ‖(fun z => z ^ 2 + c)^[n] 0‖) →
    ∃ K : ℕ, ∃ᶠ r : ℝ in 𝓝[>] 0, ∃ w : ℂ, dist c w ≤ K * r ∧
      ((∀ y ∈ ball w (2 * r), ∀ j : ℕ, ‖(fun z => z ^ 2 + y)^[j] 0‖ ≤ 2) ∨
        ∃ j : ℕ, 3 < ‖(fun z => z ^ 2 + w)^[j] 0‖ ∧
          ∀ y ∈ closedBall w r,
            ‖(fun v => v ^ 2 + y)^[j] 0 - (fun v => v ^ 2 + w)^[j] 0‖ ≤ 1) := by
  intro c hc slow
  obtain ⟨K, good⟩ := disks c (boundary_bound hc) slow
  refine ⟨K, (good.and_eventually eventually_mem_nhdsWithin).mono ?_⟩
  rintro r ⟨⟨w, hw, stable | ⟨j, hj, hd⟩⟩, hr⟩
  · exact ⟨w, hw, Or.inl stable⟩
  · exact ⟨w, hw, Or.inr ⟨j, hj, centered (param_diff j) hr hd⟩⟩

lemma to_first (disks : ∀ c ∈ frontier mandelbrotSet,
    (∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ^ 2 < ‖(fun z => z ^ 2 + c)^[n] 0‖) →
    ∃ K : ℕ, ∃ᶠ r : ℝ in 𝓝[>] 0, ∃ w : ℂ, dist c w ≤ K * r ∧
      ((∀ y ∈ ball w (2 * r), ∀ j : ℕ, ‖(fun z => z ^ 2 + y)^[j] 0‖ ≤ 2) ∨
        ∃ j : ℕ, 3 < ‖(fun z => z ^ 2 + w)^[j] 0‖ ∧
          ∀ y ∈ closedBall w r,
            ‖(fun v => v ^ 2 + y)^[j] 0 - (fun v => v ^ 2 + w)^[j] 0‖ ≤ 1)) : H1 := by
  intro c hc slow
  obtain ⟨K, good⟩ := disks c hc slow
  refine ⟨K, (good.and_eventually (near_parameter hc K)).mono ?_⟩
  rintro r ⟨⟨w, hw, stable | ⟨j, hj, osc⟩⟩, near⟩
  · exact ⟨w, hw, Or.inl stable⟩
  · obtain ⟨hw', hdisk⟩ := near w hw
    obtain ⟨m, hm, least, hbound⟩ := first_cross hw' hj
    exact ⟨w, hw, Or.inr ⟨m, hm, least, fun y hy ↦ hbound y (hdisk y hy) (osc y hy)⟩⟩

/-- Shrinking by an integer n keeps radii frequent at the right of
zero and multiplies the aperture by n. Interior parameters have stable
disks centered on themselves, with aperture zero. -/
lemma transfer (n : ℕ) (hn : 0 < n) (P : ℕ → ℂ → ℝ → Prop)
    (control : ∀ j w r, 0 < r → P j w r → ∀ z ∈ closedBall w (r / n),
      ‖deriv (fun t : ℂ => (fun v => v ^ 2 + t)^[j] 0) z‖ ≤ 1 / (r / n))
    (disks : ∀ c ∈ frontier mandelbrotSet,
    (∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ^ 2 < ‖(fun z => z ^ 2 + c)^[n] 0‖) →
    ∃ K : ℕ, ∃ᶠ r : ℝ in 𝓝[>] 0, ∃ w : ℂ, dist c w ≤ K * r ∧
      ((∀ y ∈ ball w (2 * r), ∀ j : ℕ, ‖(fun z => z ^ 2 + y)^[j] 0‖ ≤ 2) ∨
        ∃ j : ℕ, 3 < ‖(fun z => z ^ 2 + w)^[j] 0‖ ∧ P j w r)) :
    OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R2.H2 := by
  intro c orbit slow
  have hc : c ∈ mandelbrotSet := by rw [mandelbrotSet_eq]; exact orbit
  by_cases inside : c ∈ interior mandelbrotSet
  · obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
    rw [mandelbrotSet_eq] at he
    refine ⟨0, Eventually.frequently ?_⟩
    filter_upwards [(gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity) :
      ∀ᶠ r : ℝ in 𝓝 0, r < ε / 2).filter_mono nhdsWithin_le_nhds] with r hr
    exact ⟨c, by simp, Or.inl (fun _ hy ↦ he (ball_subset_ball (by linarith) hy))⟩
  have hfront : c ∈ frontier mandelbrotSet := ⟨subset_closure hc, inside⟩
  obtain ⟨K, good⟩ := disks c hfront slow
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have tend : Tendsto (fun r : ℝ ↦ r / n) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : Continuous (fun r : ℝ ↦ r / n) := by fun_prop
      simpa only [zero_div] using
        (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [eventually_mem_nhdsWithin] with r hr
      exact div_pos hr hn'
  refine ⟨K * n, tend.frequently ((good.and_eventually eventually_mem_nhdsWithin).mono ?_)⟩
  rintro r ⟨⟨w, hw, h⟩, hr⟩
  change 0 < r at hr
  refine ⟨w, ?_, ?_⟩
  · rw [Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ hn'.ne']
    exact hw
  rcases h with stable | ⟨j, hj, hp⟩
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have small : r / n ≤ r := div_le_self hr.le hn1
    exact Or.inl fun _ hy ↦ stable _ (ball_subset_ball (by linarith) hy)
  · exact Or.inr ⟨j, hj, control j w r hr hp⟩

/-- At oscillation one, the exact conversion already works with
aperture 2K and radius r/2. -/
lemma oscillation_iff (est : H2) : OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R2.H2 ↔
    ∀ c ∈ frontier mandelbrotSet,
    (∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ^ 2 < ‖(fun z => z ^ 2 + c)^[n] 0‖) →
    ∃ K : ℕ, ∃ᶠ r : ℝ in 𝓝[>] 0, ∃ w : ℂ, dist c w ≤ K * r ∧
      ((∀ y ∈ ball w (2 * r), ∀ j : ℕ, ‖(fun z => z ^ 2 + y)^[j] 0‖ ≤ 2) ∨
        ∃ j : ℕ, 3 < ‖(fun z => z ^ 2 + w)^[j] 0‖ ∧
          ∀ y ∈ closedBall w r,
            ‖(fun v => v ^ 2 + y)^[j] 0 - (fun v => v ^ 2 + w)^[j] 0‖ ≤ 1) := by
  refine ⟨to_oscillation, transfer 2 (by decide) (fun j w r ↦
    ∀ y ∈ closedBall w r,
      ‖(fun v => v ^ 2 + y)^[j] 0 - (fun v => v ^ 2 + w)^[j] 0‖ ≤ 1) ?_⟩
  intro j w r hr h
  simpa only [Nat.cast_ofNat] using centered_deriv est (param_diff j) hr h

/-- The first-crossing bound costs a factor of 14 in aperture. -/
theorem main : H1 → H2 → OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R2.H2 := by
  intro disks est
  refine transfer 14 (by decide) (fun j w r ↦
    (∀ i < j, ‖(fun z => z ^ 2 + w)^[i] 0‖ ≤ 3) ∧
      ∀ y ∈ closedBall w r, ‖(fun z => z ^ 2 + y)^[j] 0‖ ≤ 13) ?_ disks
  intro j w r hr h
  have control := est _ (param_diff j) 0 w r 13 hr (by norm_num)
    (fun y hy ↦ by simpa only [sub_zero] using h.2 y hy)
  norm_num at control ⊢
  exact control

lemma first_escape_iff (est : H2) : OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R2.H2 ↔ H1 :=
  ⟨fun disks ↦ to_first (to_oscillation disks), fun disks ↦ main disks est⟩

end OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R2_H2_R1

