import OMAReductions.R_oeis_a262700_R1_H1_R1
import Mathlib

/-!
# A squarefree kernel without a moving multiplier cutoff

We use @kumagi's discrepancy, transfer and count_le_square lemmas from
the parent reduction, building on @Pixelstorm44's square classes.
For each n the complete multiplier sum splits into a universal cubic
series and a series on a single class r times squares. Both series
include the harmless zero term, using division by zero in the reals.
The discarded total has absolute value at most 4 / log 2 uniformly in X.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_oeis_a262700_R1_H1_R1_H1_R1

open Finset
open scoped Classical

/-- A one-variable lower bound with a fixed kernel in the squarefree part
and square root of the remaining factor. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ X : ℕ, ∀ R B : ℕ → ℕ,
    (∀ n : ℕ, 2 ≤ n → Squarefree (R n) ∧ 0 < B n ∧ (B n)^2 * R n = (n^2).primeCounting) →
    -C ≤ ∑ n ∈ Icc 2 X,
      let r := R n
      let a := B n
      ((∑' t : ℕ, (((r * a * t : ℕ) : ℝ) + Real.sqrt (((r * a * t : ℕ) : ℝ)^2 - 1)) /
        ((r * t^2 : ℕ) : ℝ)^3) - ∑' d : ℕ, 1 / (d : ℝ)^3) / Real.log n / n

/-- A uniform tail bound for any sequence with quadratic decay. -/
def H2 : Prop :=
  ∀ (f : ℕ → ℝ) (K : ℝ), 0 ≤ K → (∀ d : ℕ, |f d| ≤ K / (d : ℝ)^2) →
    Summable f ∧ ∀ X : ℕ,
      |(∑' d, f d) - ∑ d ∈ Icc 1 X, f d| ≤ 2*K/((X : ℝ)+1)

theorem positive_count {n : ℕ} (hn : 2 ≤ n) : 0 < (n^2).primeCounting := by
  apply Nat.pos_of_ne_zero
  rw [ne_eq, Nat.primeCounting_eq_zero_iff]
  have := Nat.pow_le_pow_left hn 2
  omega

theorem representations : ∃ R B : ℕ → ℕ, ∀ n : ℕ, 2 ≤ n → Squarefree (R n) ∧ 0 < B n ∧ (B n)^2 * R n = (n^2).primeCounting := by
  have h : ∀ n : ℕ, ∃ r a : ℕ, 2 ≤ n →
      Squarefree r ∧ 0 < a ∧ a^2 * r = (n^2).primeCounting := by
    intro n
    by_cases hn : 2 ≤ n
    · obtain ⟨r, a, _, ha, eq, hr⟩ := Nat.sq_mul_squarefree_of_pos (positive_count hn)
      exact ⟨r, a, fun _ => ⟨hr, ha, eq⟩⟩
    · exact ⟨0, 0, fun h => (hn h).elim⟩
  choose R B h using h
  exact ⟨R, B, h⟩

theorem decay {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    |(fun d : ℕ =>
      let A : ℝ := ((d * (n^2).primeCounting : ℕ) : ℝ)
      ((if IsSquare (d * (n^2).primeCounting) then Real.sqrt A + Real.sqrt (A-1) else 0) - 1) /
        (d : ℝ)^3) d| ≤ 2 * n / (d : ℝ)^2 := by
  dsimp only
  by_cases z : d = 0
  · simp [z]
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have pd : 0 < (d : ℝ) := by positivity
  let A : ℝ := ((d * (n^2).primeCounting : ℕ) : ℝ)
  have hA : A ≤ ((d : ℝ)*n)^2 := by
    unfold A
    rw [mul_pow]
    exact_mod_cast Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) d)
      (OMA.R_oeis_a262700_R1_H1_R1.count_le_square n)
  have hu := Real.sqrt_le_iff.mpr ⟨by positivity, hA⟩
  have hv := Real.sqrt_le_sqrt (by linarith : A - 1 ≤ A)
  have hdn : 2 ≤ (d : ℝ)*n := by nlinarith
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ)^3)]
  field_simp
  split_ifs <;> apply abs_le.mpr <;> constructor <;>
    nlinarith [Real.sqrt_nonneg A, Real.sqrt_nonneg (A-1)]

theorem reindex {n r a : ℕ} (hr : Squarefree r) (ha : 0 < a)
    (he : a^2 * r = (n^2).primeCounting) :
    let P : ℕ → ℝ := fun d =>
      let A : ℝ := ((d * (n^2).primeCounting : ℕ) : ℝ)
      (if IsSquare (d * (n^2).primeCounting) then Real.sqrt A + Real.sqrt (A-1) else 0) /
        (d : ℝ)^3
    (∑' d, P d) = (∑' t : ℕ, (((r * a * t : ℕ) : ℝ) + Real.sqrt (((r * a * t : ℕ) : ℝ)^2 - 1)) /
        ((r * t^2 : ℕ) : ℝ)^3) := by
  intro P
  let g : ℕ → ℕ := fun t => r * t^2
  have inj : Function.Injective g := by
    intro t u eq
    have h : t^2 = u^2 := Nat.mul_left_cancel (Nat.pos_of_ne_zero hr.ne_zero) eq
    nlinarith
  have supp : Function.support P ⊆ Set.range g := by
    intro d hd
    have hit : IsSquare (d * (n^2).primeCounting) := by
      by_contra miss
      exact hd (by simp [P, miss])
    obtain ⟨t, ht⟩ := OMA.R_oeis_a262700_R1_H1_R1.transfer hr ha he hit
    exact ⟨t, ht.symm⟩
  rw [← inj.tsum_eq supp]
  apply tsum_congr
  intro t
  have eq : g t * (n^2).primeCounting = (r * a * t)^2 := by
    unfold g
    rw [← he]
    ring
  have hit : IsSquare (g t * (n^2).primeCounting) := ⟨r*a*t, by rw [eq, sq]⟩
  dsimp only [P]
  rw [if_pos hit, eq, Nat.cast_pow, Real.sqrt_sq (by positivity)]

theorem row_error (tail : H2) {n r a : ℕ} (hn : 2 ≤ n) (hr : Squarefree r) (ha : 0 < a)
    (he : a^2 * r = (n^2).primeCounting) (X : ℕ) :
    |((∑' t : ℕ, (((r * a * t : ℕ) : ℝ) + Real.sqrt (((r * a * t : ℕ) : ℝ)^2 - 1)) /
        ((r * t^2 : ℕ) : ℝ)^3) - ∑' d : ℕ, 1 / (d : ℝ)^3) / Real.log n / n - ∑ d ∈ Icc 1 X,
      let A : ℝ := ((d * (n^2).primeCounting : ℕ) : ℝ)
      let E := (Real.sqrt A + Real.sqrt (A-1)) *
        (Int.fract (Real.sqrt (A-1)) - Int.fract (Real.sqrt A))
      E / Real.log n / n / (d : ℝ)^3| ≤ 4 / Real.log 2 / ((X : ℝ)+1) := by
  let f := (fun d : ℕ =>
      let A : ℝ := ((d * (n^2).primeCounting : ℕ) : ℝ)
      ((if IsSquare (d * (n^2).primeCounting) then Real.sqrt A + Real.sqrt (A-1) else 0) - 1) /
        (d : ℝ)^3)
  let P := fun d : ℕ =>
      let A : ℝ := ((d * (n^2).primeCounting : ℕ) : ℝ)
      (if IsSquare (d * (n^2).primeCounting) then Real.sqrt A + Real.sqrt (A-1) else 0) /
        (d : ℝ)^3
  let Q := fun d : ℕ => 1 / (d : ℝ)^3
  obtain ⟨hs, ht⟩ := tail f (2*n) (by positivity) (decay hn)
  have hQ : Summable Q := Real.summable_one_div_nat_pow.mpr (by decide)
  have plus : (fun d => f d + Q d) = P := by
    funext d
    dsimp only [f, Q, P]
    rw [← add_div, sub_add_cancel]
  have total : ((∑' t : ℕ, (((r * a * t : ℕ) : ℝ) + Real.sqrt (((r * a * t : ℕ) : ℝ)^2 - 1)) /
        ((r * t^2 : ℕ) : ℝ)^3) - ∑' d : ℕ, 1 / (d : ℝ)^3) = ∑' d, f d := by
    rw [← reindex hr ha he]
    change (∑' d, P d) - (∑' d, Q d) = _
    rw [← plus, hs.tsum_add hQ, add_sub_cancel_right]
  have partial_eq :
      (∑ d ∈ Icc 1 X,
      let A : ℝ := ((d * (n^2).primeCounting : ℕ) : ℝ)
      let E := (Real.sqrt A + Real.sqrt (A-1)) *
        (Int.fract (Real.sqrt (A-1)) - Int.fract (Real.sqrt A))
      E / Real.log n / n / (d : ℝ)^3) = (∑ d ∈ Icc 1 X, f d) / Real.log n / n := by
    rw [Finset.sum_div, Finset.sum_div]
    apply sum_congr rfl
    intro d hd
    have h := OMA.R_oeis_a262700_R1_H1_R1.discrepancy
      (Nat.mul_pos (mem_Icc.mp hd).1 (positive_count hn))
    dsimp only [f] at h ⊢
    rw [h]
    ring
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have logs : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln : 0 < Real.log n := hl.trans_le logs
  rw [total, partial_eq, ← sub_div, ← sub_div, abs_div, abs_div,
    abs_of_pos hln, abs_of_pos hn0]
  apply (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (ht X) hln.le) hn0.le).trans
  field_simp
  linarith

theorem uniform_error (tail : H2) (X : ℕ) (R B : ℕ → ℕ)
    (h : ∀ n : ℕ, 2 ≤ n → Squarefree (R n) ∧ 0 < B n ∧ (B n)^2 * R n = (n^2).primeCounting) :
    |(∑ n ∈ Icc 2 X,
      let r := R n
      let a := B n
      ((∑' t : ℕ, (((r * a * t : ℕ) : ℝ) + Real.sqrt (((r * a * t : ℕ) : ℝ)^2 - 1)) /
        ((r * t^2 : ℕ) : ℝ)^3) - ∑' d : ℕ, 1 / (d : ℝ)^3) / Real.log n / n) -
      ∑ d ∈ Icc 1 X, ∑ n ∈ Icc 2 X,
      let A : ℝ := ((d * (n^2).primeCounting : ℕ) : ℝ)
      let E := (Real.sqrt A + Real.sqrt (A-1)) *
        (Int.fract (Real.sqrt (A-1)) - Int.fract (Real.sqrt A))
      E / Real.log n / n / (d : ℝ)^3| ≤ 4 / Real.log 2 := by
  rw [sum_comm (s := Icc 1 X), ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := Icc 2 X) (g := fun _ => 4 / Real.log 2 / ((X : ℝ)+1))
    (fun n hn => ?_)).trans
  · rw [sum_const, nsmul_eq_mul]
    have card : (((Icc 2 X).card : ℕ) : ℝ) ≤ (X : ℝ)+1 := by
      exact_mod_cast (show (Icc 2 X).card ≤ X+1 by rw [Nat.card_Icc]; omega)
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    field_simp
    linarith
  · obtain ⟨hr, ha, he⟩ := h n (mem_Icc.mp hn).1
    exact row_error tail (mem_Icc.mp hn).1 hr ha he X

theorem necessary (tail : H2) (parent : OMA.R_oeis_a262700_R1_H1_R1.H1) : H1 := by
  obtain ⟨C, hc⟩ := parent
  refine ⟨C + 4 / Real.log 2, fun X R B h => ?_⟩
  have lo := (abs_le.mp (uniform_error tail X R B h)).1
  linarith only [lo, hc X]

theorem main : H1 → H2 → OMA.R_oeis_a262700_R1_H1_R1.H1 := by
  rintro ⟨C, hc⟩ tail
  obtain ⟨R, B, h⟩ := representations
  refine ⟨C + 4 / Real.log 2, fun X => ?_⟩
  have hi := (abs_le.mp (uniform_error tail X R B h)).2
  linarith only [hi, hc X R B h]

end OMA.R_oeis_a262700_R1_H1_R1_H1_R1

