import OMAReductions.R_DirichletCharacter_simple_prop_lt_R2

-- Credit: @ihor-sokoliuk
/-!
# Derivative moments for simple zeros on the critical line

The first absolute moment and second moment are over distinct zeros on
the line, while their normalization uses all strip zeros with multiplicity.
A derivative factor kills repeated zeros. The weight may change with T.
No lower bound for the number of strip zeros is required.
-/

namespace OMA.R_DirichletCharacter_simple_prop_lt_R2_H2_R1

open ZetaZeros Filter Finset
open scoped Classical

/-- Existence of the exact finite sampling set and identification of the
derivative support in it. No primitivity is needed here. -/
def H1 : Prop := ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (T : ℝ), 0 < T →
    let f := DirichletCharacter.LFunction χ
    ∃ Z : Finset ℂ, (↑Z : Set ℂ) = {z ∈ nontrivialZeros f T (2 * T) | z.re = 1 / 2} ∧
      (Z.filter (fun z => deriv f z ≠ 0)).card = Ns f T (2 * T)

/-- Only the terms with nonzero derivative can contribute, even if the
auxiliary weight is allowed to vanish at further points. -/
theorem support_bound (Z : Finset ℂ) (f w : ℂ → ℂ) :
    (∑ z ∈ Z, ‖deriv f z * w z‖) ^ 2 ≤
      ((Z.filter (fun z => deriv f z ≠ 0)).card : ℝ) *
        ∑ z ∈ Z, ‖deriv f z * w z‖ ^ 2 := by
  have keep (g : ℂ → ℝ) (hg : ∀ z, deriv f z = 0 → g z = 0) :
      ∑ z ∈ Z.filter (fun z => deriv f z ≠ 0), g z = ∑ z ∈ Z, g z := by
    rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : deriv f z = 0
    · simp [h, hg z h]
    · simp [h]
  rw [← keep (fun z => ‖deriv f z * w z‖) (by intro z h; simp [h]),
    ← keep (fun z => ‖deriv f z * w z‖ ^ 2) (by intro z h; simp [h])]
  exact sq_sum_le_card_mul_sum_sq

/-- The same bound for a Dirichlet polynomial of arbitrary length. -/
theorem polynomial_bound (Z : Finset ℂ) (f : ℂ → ℂ) (m : ℕ) (c : ℕ → ℂ) :
    let w := fun z : ℂ => ∑ n ∈ Icc 1 m, c n / (n : ℂ) ^ z
    (∑ z ∈ Z, ‖deriv f z * w z‖) ^ 2 ≤
      ((Z.filter (fun z => deriv f z ≠ 0)).card : ℝ) *
        ∑ z ∈ Z, ‖deriv f z * w z‖ ^ 2 :=
  support_bound Z f _

/-- Transfer without a positive second moment or a positive zero count. -/
theorem moment_transfer (Z : Finset ℂ) (f w : ℂ → ℂ) (n : ℕ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (first : A * n ≤ ∑ z ∈ Z, ‖deriv f z * w z‖)
    (second : (∑ z ∈ Z, ‖deriv f z * w z‖ ^ 2) ≤ B * n) :
    A ^ 2 / B * n ≤ ((Z.filter (fun z => deriv f z ≠ 0)).card : ℝ) := by
  by_cases hn : n = 0
  · rw [hn, Nat.cast_zero, mul_zero]
    positivity
  have hn' : (0 : ℝ) < n := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hB]
  apply le_of_mul_le_mul_right _ hn'
  calc
    A ^ 2 * n * n = (A * n) ^ 2 := by ring
    _ ≤ (∑ z ∈ Z, ‖deriv f z * w z‖) ^ 2 := pow_le_pow_left₀ (by positivity) first _
    _ ≤ _ := (support_bound Z f w).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left second (by positivity))

theorem rational_margin {x y : ℝ} (hlt : x < y) (hy : 0 < y) :
    ∃ a b : ℕ, 0 < b ∧ x < (a : ℝ) / b ∧ (a : ℝ) / b < y := by
  obtain ⟨q, hq, h⟩ := exists_rat_btwn (max_lt hlt hy)
  have hp : 0 < (q : ℝ) := (le_max_right _ _).trans_lt hq
  have hn : 0 < q.num := Rat.num_pos.mpr (Rat.cast_pos.mp hp)
  refine ⟨q.num.toNat, q.den, q.pos, ?_⟩
  have he : ((q.num.toNat : ℕ) : ℝ) / q.den = (q : ℝ) := by
    rw [Rat.cast_def, ← Int.cast_natCast, Int.toNat_of_nonneg hn.le]
  rw [he]
  exact ⟨(le_max_left _ _).trans_lt hq, h⟩

/-- First and second absolute moments on distinct critical-line zeros.
The constants are fixed per primitive character. Both the weight and any
parameters used to construct it may vary with the height. -/
def H2 : Prop := ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ 2 - montgomeryTaylorConst⁻¹ < A ^ 2 / B ∧
      ∀ᶠ T : ℝ in atTop,
        let f := DirichletCharacter.LFunction χ
        let n := N f T (2 * T)
        0 < n → ∀ Z : Finset ℂ,
          (↑Z : Set ℂ) = {z ∈ nontrivialZeros f T (2 * T) | z.re = 1 / 2} →
          ∃ w : ℂ → ℂ, A * n ≤ (∑ z ∈ Z, ‖deriv f z * w z‖) ∧
            (∑ z ∈ Z, ‖deriv f z * w z‖ ^ 2) ≤ B * n

theorem main : H1 → H2 → OMA.R_DirichletCharacter_simple_prop_lt_R2.H2 := by
  intro support moments M _ χ hp
  obtain ⟨A, B, ha, hb, hcut, hlarge⟩ := moments M χ hp
  obtain ⟨a, b, hbp, hlo, hhi⟩ := rational_margin hcut (by positivity)
  refine ⟨a, b, hbp, hlo, ?_⟩
  intro j _
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hlarge.and (eventually_gt_atTop 0))
  refine ⟨T₀, ?_⟩
  intro T hT
  obtain ⟨h, ht⟩ := hT₀ T hT
  let f := DirichletCharacter.LFunction χ
  let n := N f T (2 * T)
  let s := Ns f T (2 * T)
  change j * a * n ≤ j * b * s + b * n
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  obtain ⟨Z, hZ, hs⟩ := support M χ T ht
  obtain ⟨w, h1, h2⟩ := h hn Z hZ
  have hreal : (a : ℝ) / b * n ≤ (s : ℝ) := by
    refine (mul_le_mul_of_nonneg_right hhi.le (Nat.cast_nonneg n)).trans ?_
    rw [← show (Z.filter (fun z => deriv f z ≠ 0)).card = s from hs]
    exact moment_transfer Z f w n ha hb h1 h2
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < b), mul_comm (s : ℝ)] at hreal
  have hnat : a * n ≤ b * s := by exact_mod_cast hreal
  rw [mul_assoc, mul_assoc]
  exact (Nat.mul_le_mul_left j hnat).trans (Nat.le_add_right _ _)

end OMA.R_DirichletCharacter_simple_prop_lt_R2_H2_R1
