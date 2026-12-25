import OMAReductions.R_Erdos1030_erdos_1030_R2
import Mathlib

/-!
# Erdős 1030, local regularity and the exponential growth rate

Credit: @ihor-sokoliuk

A Tauberian argument on log R(k,k) uses two separate inputs. The first
is convergence of the exponential growth rate. The second controls only
downward changes of log ratios on short proportional intervals.
-/

namespace OMA.R_Erdos1030_erdos_1030_R2_H2_R2

open Filter SimpleGraph
open scoped Topology

/-- Existence of the logarithmic growth rate. -/
def H1 : Prop :=
  ∃ L : ℝ, Tendsto (fun n : ℕ => Real.log (classicalRamsey n n : ℝ) / n) atTop (𝓝 L)

/-- The log ratio cannot drop by a fixed amount over an arbitrarily
small relative increase in the parameter, far enough out. -/
def H2 : Prop :=
  let f := fun n : ℕ => Real.log (classicalRamsey n n : ℝ)
  ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ j : ℕ, n ≤ j → C * (j - n) ≤ n → f (n+1) - f n ≤ f (j+1) - f j + ε

/-- Real first-difference Tauberian theorem, with integer windows. -/
def H3 : Prop :=
  ∀ (f : ℕ → ℝ) (L : ℝ), Tendsto (fun n : ℕ => f n / n) atTop (𝓝 L) →
    (∀ ε : ℝ, 0 < ε → ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ j : ℕ, n ≤ j → C * (j - n) ≤ n → f (n+1) - f n ≤ f (j+1) - f j + ε) →
    Tendsto (fun n => f (n+1) - f n) atTop (𝓝 L)

/-- The lower bound in the parent file ensures both log arguments
are positive on the tail. -/
lemma positive_diag {n : ℕ} (hn : 3 ≤ n) : 0 < (classicalRamsey n n : ℝ) := by
  exact_mod_cast (show 0 < 2 ^ ((n - 2) / 2) by positivity).trans (OMA.R_Erdos1030_erdos_1030_R2.erdos_1947_lower_bound hn)

/-- The Cesàro direction, including the initial term. -/
lemma slope_of_step {f : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n => f (n+1) - f n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => f n / n) atTop (𝓝 L) := by
  have ht := h.cesaro.add (tendsto_const_div_atTop_nhds_zero_nat (f 0))
  rw [add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [Finset.sum_range_sub, div_eq_mul_inv]
  ring

/-- Both hypotheses are necessary. In particular, logarithms of the
quotients converge since the parent's bound excludes a zero limit. -/
lemma necessary (h : OMA.R_Erdos1030_erdos_1030_R2.H2) : H1 ∧ H2 := by
  obtain ⟨r, hr⟩ := h
  have hrpos : 0 < r := (by positivity : 0 < Real.sqrt 2).trans_le
    (OMA.R_Erdos1030_erdos_1030_R2.limit_ge_sqrt_two hr)
  let f := fun n : ℕ => Real.log (classicalRamsey n n : ℝ)
  have hstep : Tendsto (fun n => f (n+1) - f n) atTop (𝓝 (Real.log r)) := by
    refine ((Real.continuousAt_log hrpos.ne').tendsto.comp hr).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact Real.log_div (positive_diag (show 3 ≤ n+1 by omega)).ne' (positive_diag hn).ne'
  refine ⟨⟨_, slope_of_step hstep⟩, ?_⟩
  change ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ j : ℕ, n ≤ j → C * (j - n) ≤ n → f (n+1) - f n ≤ f (j+1) - f j + ε
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hstep (ε / 2) (half_pos hε))
  refine ⟨1, le_rfl, eventually_atTop.2 ⟨N, ?_⟩⟩
  intro n hn j hnj _
  have hx := hN n hn
  have hy := hN j (hn.trans hnj)
  rw [Real.dist_eq, abs_lt] at hx hy
  linarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos1030_erdos_1030_R2.H2 := by
  rintro ⟨L, hL⟩ hslow htaub
  let f := fun n : ℕ => Real.log (classicalRamsey n n : ℝ)
  have hstep := htaub f L hL hslow
  refine ⟨Real.exp L, (Real.continuous_exp.continuousAt.tendsto.comp hstep).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 3] with n hn
  change Real.exp (f (n+1) - f n) = _
  rw [Real.exp_sub, show Real.exp (f n) = _ from Real.exp_log (positive_diag hn),
    show Real.exp (f (n+1)) = _ from Real.exp_log (positive_diag (show 3 ≤ n+1 by omega))]

end OMA.R_Erdos1030_erdos_1030_R2_H2_R2

