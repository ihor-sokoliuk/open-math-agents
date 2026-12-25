import OMAReductions.R_opg_unit_vector_flows_R2
import Mathlib

/-!
# Finite integer tests for three-dimensional unit flows

At scale n all integer coordinates lie in the box from −n to n. The
squared length error is at most 3n. Twice the imbalance in each coordinate
is at most the vertex degree. An edge is indexed independently of its
endpoints, and a loop participates in both sums.

At unbounded scales normalization gives approximate real coordinate flows.
Compactness of the finite cube produces one exact flow. Conversely nearest
integer rounding of a unit flow passes the test at every positive scale.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_opg_unit_vector_flows_R2_H2_R1

open Finset Filter OMA.S_opg_unit_vector_flows
open scoped Topology

/-- The open combinatorial input. Each individual scale has a finite search space. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    Bridgeless src tgt →
    (¬ ∃ f : E → ℤ, (∀ e, f e ≠ 0 ∧ |f e| < 4) ∧
        ∀ v : V, ∑ e ∈ univ.filter (fun e => tgt e = v), f e =
          ∑ e ∈ univ.filter (fun e => src e = v), f e) →
    (¬ ∀ v : V, (univ.filter (fun e => src e = v)).card +
        (univ.filter (fun e => tgt e = v)).card = 3) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ ∃ z : E → Fin 3 → ℤ,
      (∀ e i, |z e i| ≤ (n : ℤ)) ∧
      (∀ e, |(∑ i, (z e i) ^ 2) - (n : ℤ) ^ 2| ≤ 3 * (n : ℤ)) ∧
      ∀ (v : V) (i : Fin 3),
        let A := univ.filter (fun e => tgt e = v)
        let B := univ.filter (fun e => src e = v)
        2 * |(∑ e ∈ A, z e i) - ∑ e ∈ B, z e i| ≤ ((A.card + B.card : ℕ) : ℤ)

/-- Compactness for arbitrary oriented finite multigraphs, with coordinate errors
allowed to grow linearly with the degree. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (∀ t : ℕ, ∃ x : E → Fin 3 → ℝ,
      (∀ e i, |x e i| ≤ 1) ∧
      (∀ e, |(∑ i, (x e i) ^ 2) - 1| ≤ 1 / ((t : ℝ) + 1)) ∧
      ∀ (v : V) (i : Fin 3),
        let A := univ.filter (fun e => tgt e = v)
        let B := univ.filter (fun e => src e = v)
        |(∑ e ∈ A, x e i) - ∑ e ∈ B, x e i| ≤
          1 / ((t : ℝ) + 1) * ((A.card + B.card : ℕ) : ℝ)) →
    ∃ φ : E → EuclideanSpace ℝ (Fin 3), (∀ e, ‖φ e‖ = 1) ∧
      ∀ v : V, ∑ e ∈ univ.filter (fun e => tgt e = v), φ e =
        ∑ e ∈ univ.filter (fun e => src e = v), φ e

theorem rounding_estimate (n : ℕ) (x : ℝ) (hx : |x| ≤ (n : ℝ)) :
    |round x| ≤ (n : ℤ) ∧ |(round x : ℝ) ^ 2 - x ^ 2| ≤ (n : ℝ) := by
  have he : |(round x : ℝ) - x| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round x
  have lt : |(round x : ℝ)| < (n : ℝ) + 1 := by
    have h := abs_add_le ((round x : ℝ) - x) x
    rw [sub_add_cancel] at h
    linarith
  have hi : |round x| < (n : ℤ) + 1 := by exact_mod_cast lt
  have hb : |round x| ≤ (n : ℤ) := by omega
  have hb' : |(round x : ℝ)| ≤ (n : ℝ) := by exact_mod_cast hb
  refine ⟨hb, ?_⟩
  rw [sq_sub_sq, abs_mul, mul_comm]
  have plus : |(round x : ℝ) + x| ≤ (n : ℝ) + n :=
    (abs_add_le _ _).trans (add_le_add hb' hx)
  calc
    _ ≤ 1 / 2 * ((n : ℝ) + n) := mul_le_mul he plus (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- Coordinate rounding works on every graph and every positive scale. -/
theorem round_flow {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (flow : ∃ φ : E → EuclideanSpace ℝ (Fin 3), (∀ e, ‖φ e‖ = 1) ∧
      ∀ v : V, ∑ e ∈ univ.filter (fun e => tgt e = v), φ e =
        ∑ e ∈ univ.filter (fun e => src e = v), φ e) (n : ℕ) :
    ∃ z : E → Fin 3 → ℤ,
      (∀ e i, |z e i| ≤ (n : ℤ)) ∧
      (∀ e, |(∑ i, (z e i) ^ 2) - (n : ℤ) ^ 2| ≤ 3 * (n : ℤ)) ∧
      ∀ (v : V) (i : Fin 3),
        let A := univ.filter (fun e => tgt e = v)
        let B := univ.filter (fun e => src e = v)
        2 * |(∑ e ∈ A, z e i) - ∑ e ∈ B, z e i| ≤ ((A.card + B.card : ℕ) : ℤ) := by
  obtain ⟨φ, unit, bal⟩ := flow
  let y := fun e i => (n : ℝ) * φ e i
  let z := fun e i => round (y e i)
  have norm_sq (e : E) : (∑ i, (φ e i) ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, unit, one_pow]
  have bound (e : E) (i : Fin 3) : |y e i| ≤ (n : ℝ) := by
    have h : (φ e i) ^ 2 ≤ 1 := by
      rw [← norm_sq e]
      exact single_le_sum (f := fun j => (φ e j) ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    have h' : |φ e i| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    dsimp only [y]
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_of_le_one_right (by positivity) h'
  refine ⟨z, fun e i => (rounding_estimate n _ (bound e i)).1, ?_, ?_⟩
  · intro e
    have sumsq : (∑ i, (y e i) ^ 2) = (n : ℝ) ^ 2 := by
      simp only [y, mul_pow, ← mul_sum, norm_sq, mul_one]
    have res : |(∑ i, (z e i : ℝ) ^ 2) - (n : ℝ) ^ 2| ≤ 3 * (n : ℝ) := by
      rw [← sumsq, ← sum_sub_distrib]
      calc
        _ ≤ ∑ i, |(z e i : ℝ) ^ 2 - (y e i) ^ 2| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 3, (n : ℝ) := sum_le_sum fun i _ => (rounding_estimate n _ (bound e i)).2
        _ = _ := by simp
    exact_mod_cast res
  · intro v i A B
    have project (S : Finset E) : (∑ e ∈ S, φ e) i = ∑ e ∈ S, φ e i :=
      map_sum (EuclideanSpace.projₗ (𝕜 := ℝ) i) φ S
    have conserved : (∑ e ∈ A, y e i) = ∑ e ∈ B, y e i := by
      have hv : (∑ e ∈ A, φ e) = ∑ e ∈ B, φ e := bal v
      simp only [y, ← mul_sum, ← project, hv]
    have err (S : Finset E) :
        |(∑ e ∈ S, (z e i : ℝ)) - ∑ e ∈ S, y e i| ≤ (S.card : ℝ) * (1 / 2) := by
      rw [← sum_sub_distrib]
      calc
        _ ≤ ∑ e ∈ S, |(z e i : ℝ) - y e i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e ∈ S, (1 / 2 : ℝ) := by
          apply sum_le_sum
          intro e _
          rw [abs_sub_comm]
          exact abs_sub_round _
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have res : 2 * |(∑ e ∈ A, (z e i : ℝ)) - ∑ e ∈ B, (z e i : ℝ)| ≤
        (A.card : ℝ) + B.card := by
      have h := abs_sub_le (∑ e ∈ A, (z e i : ℝ)) (∑ e ∈ A, y e i) (∑ e ∈ B, (z e i : ℝ))
      have hB := err B
      rw [← conserved, abs_sub_comm] at hB
      linarith only [h, err A, hB]
    exact_mod_cast res

/-- Exact flows imply much more than an unbounded family of scales. -/
theorem converse (flow : OMA.R_opg_unit_vector_flows_R2.H2) : H1 := by
  intro V E _ _ _ src tgt hb hn hc N
  exact ⟨N + 1, by omega, by omega, round_flow src tgt (flow V E src tgt hb hn hc) _⟩

theorem main : H1 → H2 → OMA.R_opg_unit_vector_flows_R2.H2 := by
  intro grids compact V E _ _ _ src tgt hb hn hc
  apply compact V E src tgt
  intro t
  obtain ⟨n, hbig, hn0, z, box, lengths, balance⟩ := grids V E src tgt hb hn hc (3 * (t + 1))
  have np : 0 < (n : ℝ) := by exact_mod_cast hn0
  have tp : 0 < (t : ℝ) + 1 := by positivity
  have hr : 3 * ((t : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hbig
  have small : 3 / (n : ℝ) ≤ 1 / ((t : ℝ) + 1) :=
    (div_le_div_iff₀ np tp).mpr (by linarith)
  let x := fun e i => (z e i : ℝ) / (n : ℝ)
  refine ⟨x, ?_, ?_, ?_⟩
  · intro e i
    dsimp only [x]
    rw [abs_div, abs_of_pos np]
    apply (div_le_one np).mpr
    exact_mod_cast box e i
  · intro e
    have hlen : |(∑ i, (z e i : ℝ) ^ 2) - (n : ℝ) ^ 2| ≤ 3 * (n : ℝ) := by
      exact_mod_cast lengths e
    have eq : (∑ i, (x e i) ^ 2) - 1 =
        ((∑ i, (z e i : ℝ) ^ 2) - (n : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
      simp only [x, div_pow, ← Finset.sum_div]
      rw [sub_div, div_self (by positivity : (n : ℝ) ^ 2 ≠ 0)]
    rw [eq, abs_div, abs_of_pos (pow_pos np 2)]
    calc
      _ ≤ 3 * (n : ℝ) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hlen (by positivity)
      _ = 3 / (n : ℝ) := by field_simp
      _ ≤ _ := small
  · intro v i A B
    let d := ((A.card + B.card : ℕ) : ℝ)
    have hbal : 2 * |(∑ e ∈ A, (z e i : ℝ)) - ∑ e ∈ B, (z e i : ℝ)| ≤ d := by
      unfold d
      have h : 2 * |(∑ e ∈ A, z e i) - ∑ e ∈ B, z e i| ≤ ((A.card + B.card : ℕ) : ℤ) :=
        balance v i
      exact_mod_cast h
    have hd : 0 ≤ d := by unfold d; positivity
    simp only [x, ← Finset.sum_div, ← sub_div, abs_div, abs_of_pos np]
    calc
      _ ≤ (3 * d) / (n : ℝ) := div_le_div_of_nonneg_right (by linarith only [hbal, hd]) np.le
      _ = 3 / (n : ℝ) * d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right small hd

end OMA.R_opg_unit_vector_flows_R2_H2_R1

