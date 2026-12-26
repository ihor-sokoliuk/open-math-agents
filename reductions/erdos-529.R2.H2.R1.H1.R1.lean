import OMAReductions.R_erdos_529_R2_H2_R1

/-! # The horizontal crossing imbalance of full planar walks

Following the planar squared-mean formulation of @green1052 and the walk model
of @timlantin, count right minus left crossings of all horizontal unit edges
whose left endpoint has nonnegative first coordinate. Each step is counted
with the multiplicity of its full self-avoiding walk.
-/
namespace OMA.R_erdos_529_R2_H2_R1_H1_R1

open Filter OMA.S_erdos_529

/-- An integer-only growth criterion for the net positive-half-line crossings. -/
def H1 : Prop := ∀ M : ℕ, ∀ᶠ n : ℕ in atTop,
  let B := ∑ w ∈ selfAvoidingWalks 2 n, ∑ j : Fin n,
        ((if 0 ≤ position w j.val 0 ∧ step (w j) 0 = 1 then (1 : ℤ) else 0) -
        (if 0 < position w j.val 0 ∧ step (w j) 0 = -1 then (1 : ℤ) else 0))
  (M : ℤ) * n * ((selfAvoidingWalks 2 n).card : ℤ)^2 ≤ B^2

/-- The crossing count is the sum of the positive parts of horizontal endpoints;
the two sharp planar norm comparisons bound the total Euclidean length. -/
def H2 : Prop := ∀ n : ℕ,
  let B := ∑ w ∈ selfAvoidingWalks 2 n, ∑ j : Fin n,
        ((if 0 ≤ position w j.val 0 ∧ step (w j) 0 = 1 then (1 : ℤ) else 0) -
        (if 0 < position w j.val 0 ∧ step (w j) 0 = -1 then (1 : ℤ) else 0))
  let C := (selfAvoidingWalks 2 n).card
  0 < C ∧ B = ∑ w ∈ selfAvoidingWalks 2 n, max (position w n 0) 0 ∧
    8 * (B : ℝ)^2 ≤ ((C : ℝ)*d 2 n)^2 ∧ ((C : ℝ)*d 2 n)^2 ≤ 16 * (B : ℝ)^2

theorem main : H1 → H2 → OMA.R_erdos_529_R2_H2_R1.H1 := by
  intro count geom M
  obtain ⟨m, hm⟩ := exists_nat_ge M
  filter_upwards [count m] with n h
  let B : ℤ := ∑ w ∈ selfAvoidingWalks 2 n, ∑ j : Fin n,
        ((if 0 ≤ position w j.val 0 ∧ step (w j) 0 = 1 then (1 : ℤ) else 0) -
        (if 0 < position w j.val 0 ∧ step (w j) 0 = -1 then (1 : ℤ) else 0))
  let C := (selfAvoidingWalks 2 n).card
  obtain ⟨hc, _, low, _⟩ := geom n
  change 8 * (B : ℝ)^2 ≤ ((C : ℝ) * d 2 n)^2 at low
  change (m : ℤ) * n * (C : ℤ)^2 ≤ B^2 at h
  have h' : (m : ℝ) * n * (C : ℝ)^2 ≤ (B : ℝ)^2 := by exact_mod_cast h
  have pos : 0 < (C : ℝ)^2 := by
    have : 0 < C := hc
    positivity
  apply (le_of_mul_le_mul_right (a := (C : ℝ)^2) · pos)
  calc M * n * (C : ℝ)^2 ≤ (m : ℝ) * n * (C : ℝ)^2 := by gcongr
       _ ≤ (B : ℝ)^2 := h'
       _ ≤ 8 * (B : ℝ)^2 := by nlinarith [sq_nonneg (B : ℝ)]
       _ ≤ d 2 n ^ 2 * (C : ℝ)^2 := by nlinarith [low]

/-- The integer growth condition also follows from the planar statement. -/
theorem converse (h : OMA.R_erdos_529_R2_H2_R1.H1) (geom : H2) : H1 := by
  intro m
  filter_upwards [h (16 * (m : ℝ))] with n big
  let B : ℤ := ∑ w ∈ selfAvoidingWalks 2 n, ∑ j : Fin n,
        ((if 0 ≤ position w j.val 0 ∧ step (w j) 0 = 1 then (1 : ℤ) else 0) -
        (if 0 < position w j.val 0 ∧ step (w j) 0 = -1 then (1 : ℤ) else 0))
  let C := (selfAvoidingWalks 2 n).card
  obtain ⟨_, _, _, hi⟩ := geom n
  change ((C : ℝ) * d 2 n)^2 ≤ 16 * (B : ℝ)^2 at hi
  change (m : ℤ) * n * (C : ℤ)^2 ≤ B^2
  have hmul := mul_le_mul_of_nonneg_right big (sq_nonneg (C : ℝ))
  have : (m : ℝ) * n * (C : ℝ)^2 ≤ (B : ℝ)^2 := by nlinarith
  exact_mod_cast this

end OMA.R_erdos_529_R2_H2_R1_H1_R1
