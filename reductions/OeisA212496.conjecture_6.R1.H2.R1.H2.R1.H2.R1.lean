import OMAReductions.R_OeisA212496_conjecture_6_R1_H2_R1_H2_R1
import Mathlib

/-!
# Abel summation for A212496 at a mesh endpoint

Write F(n) = b(n) - a(n)/n. This is a Cesàro mean of b, and its differences
use only unweighted signed sums. The parent's identity by @William7743 gives
the exact sign and the floor in the relation to the Liouville sums.
A one-sided estimate on future blocks suffices. The Liouville limit and
the quantitative block estimate remain explicit hypotheses.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_OeisA212496_conjecture_6_R1_H2_R1_H2_R1_H2_R1

open Finset Filter OeisA212496
open scoped Topology ArithmeticFunction.Omega

/-- The qualitative Liouville limit, without any assigned rate. -/
def H1 : Prop :=
  let T := fun x : ℕ => ∑ k ∈ Finset.Icc 1 x,
      (ArithmeticFunction.liouville k : ℚ) / (k : ℚ)
  Tendsto (fun n => (T n : ℝ)) atTop (𝓝 0)

/-- A cancellation estimate involving only the unweighted signed sums after m.
The geometric scale and the ratio may depend on the mesh endpoint. -/
def H2 : Prop := ∀ j i : ℕ, 250000 ≤ j → i < 20001 →
  let q := 10000 * j^2
  let a := q + i*j
  let m := a + j
  750000000000000 < m →
  (∀ n : ℕ, q ≤ n → n ≤ m → m ≤ n + 100*j → OeisA212496.b n < 0) →
  (300 ≤ Real.log (Real.log (q : ℝ)) →
    ∀ n : ℕ, q ≤ n → n ≤ q + 20001*j → OeisA212496.b n < 0) →
  ∃ (R : ℕ) (B ρ : ℝ), 2 ≤ R ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    B < Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) - (j : ℝ) / (a : ℝ) +
      (OeisA212496.a m : ℝ) / m ∧
    ∀ t : ℕ, (∑ k ∈ Ico (R ^ t * m) (R ^ (t + 1) * m),
      (OeisA212496.a k : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1))) ≤
      B * (1 - ρ) * ρ ^ t

/-- Exact finite Abel and Cesàro identities, with the term at n retained. -/
def H3 : Prop :=
  let F := fun n : ℕ => (b n : ℝ) - (a n : ℝ) / (n : ℝ)
  (∀ u v : ℕ, u ≤ v → F v - F u =
    ∑ k ∈ Ico u v, (a k : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1))) ∧
  (∀ n : ℕ, 0 < n → F n = (n : ℝ)⁻¹ * ∑ k ∈ range n, (b k : ℝ))

/-- The exact upper endpoint convention for the two Liouville sums. -/
theorem endpoint (n : ℕ) :
    let T := fun x : ℕ => ∑ k ∈ Finset.Icc 1 x,
      (ArithmeticFunction.liouville k : ℚ) / (k : ℚ)
    ((T n + T (n / 2) : ℚ) : ℝ) = -(b n : ℝ) := by
  let T := fun x : ℕ => ∑ k ∈ Finset.Icc 1 x,
      (ArithmeticFunction.liouville k : ℚ) / (k : ℚ)
  have hb : b n = -T n - T (n / 2) :=
    OMA.R_OeisA212496_conjecture_6_R1_H2_R1_H2_R1.b_eq_neg_T_sub_T n
  change ((T n + T (n / 2) : ℚ) : ℝ) = -(b n : ℝ)
  rw [hb]
  push_cast
  ring

/-- Finite Abel formula with both floors explicit, also at odd endpoints. -/
theorem future_difference (abel : H3) {u v : ℕ} (huv : u ≤ v) :
    let T := fun x : ℕ => ∑ k ∈ Finset.Icc 1 x,
      (ArithmeticFunction.liouville k : ℚ) / (k : ℚ)
    ((T u + T (u / 2) : ℚ) : ℝ) - ((T v + T (v / 2) : ℚ) : ℝ) =
      (a v : ℝ) / v - (a u : ℝ) / u +
      ∑ k ∈ Ico u v, (a k : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
  dsimp only
  rw [endpoint u, endpoint v, ← abel.1 u v huv]
  ring

theorem limit_b (qualitative : H1) :
    Tendsto (fun n => (b n : ℝ)) atTop (𝓝 0) := by
  let T := fun x : ℕ => ∑ k ∈ Finset.Icc 1 x,
      (ArithmeticFunction.liouville k : ℚ) / (k : ℚ)
  change Tendsto (fun n => (T n : ℝ)) atTop (𝓝 0) at qualitative
  have half : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (2 * k)] with n hn
    omega
  have h := qualitative.neg.sub (qualitative.comp half)
  rw [neg_zero, sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    have hb : b n = -T n - T (n / 2) :=
      OMA.R_OeisA212496_conjecture_6_R1_H2_R1_H2_R1.b_eq_neg_T_sub_T n
    change -(T n : ℝ) - (T (n / 2) : ℝ) = (b n : ℝ)
    rw [hb, Rat.cast_sub, Rat.cast_neg]

theorem limit_adjusted (qualitative : H1) (abel : H3) :
    Tendsto (fun n : ℕ => (b n : ℝ) - (a n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  apply (limit_b qualitative).cesaro.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact (abel.2 n hn).symm

/-- One-sided geometric block bounds control the whole tail.
The coefficient B is allowed to be signed. -/
theorem geometric_tail {f : ℕ → ℝ} {B ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hlim : Tendsto f atTop (𝓝 0))
    (hblock : ∀ t : ℕ, f (t + 1) - f t ≤ B * (1 - ρ) * ρ ^ t) :
    -f 0 ≤ B := by
  have bound (t : ℕ) : f t - f 0 ≤ B * (1 - ρ ^ t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        _ = (f t - f 0) + (f (t + 1) - f t) := by ring
        _ ≤ B * (1 - ρ ^ t) + B * (1 - ρ) * ρ ^ t := add_le_add ih (hblock t)
        _ = _ := by rw [pow_succ]; ring
  have left : Tendsto (fun t => f t - f 0) atTop (𝓝 (0 - f 0)) :=
    hlim.sub tendsto_const_nhds
  have right : Tendsto (fun t : ℕ => B * (1 - ρ ^ t)) atTop (𝓝 (B * (1 - 0))) :=
    tendsto_const_nhds.mul
      (tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ'))
  simpa using le_of_tendsto_of_tendsto' left right bound

theorem main : H1 → H2 → H3 → OMA.R_OeisA212496_conjecture_6_R1_H2_R1_H2_R1.H2 := by
  intro qualitative estimates abel j i hj hi
  let q := 10000 * j ^ 2
  let A := q + i * j
  let m := A + j
  dsimp only
  intro hm hnear hrow
  obtain ⟨R, B, ρ, hR, hρ, hρ', hbudget, hblock⟩ :=
    estimates j i hj hi hm hnear hrow
  let F := fun n : ℕ => (b n : ℝ) - (a n : ℝ) / (n : ℝ)
  let x := fun t : ℕ => R ^ t * m
  have hm0 : 0 < m := by unfold m; omega
  have hx : Tendsto x atTop atTop := by
    have hp := tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < R)
    exact tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_right (R ^ t) hm0) hp
  have limit : Tendsto (fun t => F (x t)) atTop (𝓝 0) :=
    (limit_adjusted qualitative abel).comp hx
  have step (t : ℕ) : F (x (t + 1)) - F (x t) ≤ B * (1 - ρ) * ρ ^ t := by
    have hle : x t ≤ x (t + 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    exact (abel.1 _ _ hle).trans_le (hblock t)
  have small := geometric_tail hρ hρ' limit step
  have h0 : x 0 = m := by simp [x]
  change -F (x 0) ≤ B at small
  rw [h0] at small
  change -((b m : ℝ) - (a m : ℝ) / m) ≤ B at small
  change B < Real.log (Real.log (A : ℝ)) / Real.sqrt (m : ℝ) - (j : ℝ) / A +
      (a m : ℝ) / m at hbudget
  let T := fun x : ℕ => ∑ k ∈ Finset.Icc 1 x,
      (ArithmeticFunction.liouville k : ℚ) / (k : ℚ)
  change ((T m + T (m / 2) : ℚ) : ℝ) <
    Real.log (Real.log (A : ℝ)) / Real.sqrt (m : ℝ) - (j : ℝ) / A
  rw [endpoint m]
  linarith only [small, hbudget]

end OMA.R_OeisA212496_conjecture_6_R1_H2_R1_H2_R1_H2_R1

