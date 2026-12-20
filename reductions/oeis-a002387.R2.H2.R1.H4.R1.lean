import OMAReductions.R_oeis_a002387_R2_H2_R1

/-!
# Narrow localization for the odd harmonic threshold

The quadratic envelope in the ancestor by @Pixelstorm44 admits an
inverse-power refinement in x = k(k+1). The two endpoints differ by
exactly 1/(40*x^4). Below this interval the arithmetic input excludes
the exponential value. Above it the harmonic comparison is automatic.
Both residual conditions are also necessary given the analytic bounds.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_oeis_a002387_R2_H2_R1_H4_R1

open Real

/-- Exclusion of the lower closed interval, with no harmonic comparison. -/
def H1 : Prop :=
  ∀ n k : ℕ, 100 < n → Odd n → 675211 < k →
    let x := (k : ℝ) * (k+1)
    let L := x + 1/3 - 1/(90*x) + 53/(5670*x^2) - 3929/(340200*x^3)
    (k : ℝ)^2 + k + 1/3 - 1/(54*((k : ℝ)+1)^2) ≤
      exp (2*((n : ℝ)-eulerMascheroniConstant)) →
    L < exp (2*((n : ℝ)-eulerMascheroniConstant))

/-- The exact rational comparison is needed only in the open band. -/
def H2 : Prop :=
  ∀ n k : ℕ, 100 < n → Odd n → 675211 < k →
    let x := (k : ℝ) * (k+1)
    let L := x + 1/3 - 1/(90*x) + 53/(5670*x^2) - 3929/(340200*x^3)
    L < exp (2*((n : ℝ)-eulerMascheroniConstant)) →
    exp (2*((n : ℝ)-eulerMascheroniConstant)) < L + (1/40)/x^4 →
    harmonic k ≤ (n : ℚ)

/-- The analytic expansion with an explicit remainder. -/
def H3 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let x := (k : ℝ) * (k+1)
    let L := x + 1/3 - 1/(90*x) + 53/(5670*x^2) - 3929/(340200*x^3)
    L < exp (2*((harmonic k : ℝ)-eulerMascheroniConstant)) ∧
    exp (2*((harmonic k : ℝ)-eulerMascheroniConstant)) < L + (1/40)/x^4

/-- The exceptional band is internal and has width at most 1/(40*k^8). -/
theorem band_inside (k : ℝ) (hk : 4 ≤ k) :
    let x := k * (k+1)
    let L := x + 1/3 - 1/(90*x) + 53/(5670*x^2) - 3929/(340200*x^3)
    k^2 + k + 1/3 - 1/(54*(k+1)^2) < L ∧
    L + (1/40)/x^4 < k^2 + k + 1/3 ∧
    (1/40)/x^4 ≤ 1/(40*k^8) := by
  have hk0 : 0 < k := by linarith
  dsimp only
  let z := k-4
  have hz : 0 ≤ z := by dsimp [z]; linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    apply sub_pos.mp
    rw [show k = z+4 by dsimp [z]; ring]
    ring_nf
    positivity
  · field_simp
    apply sub_pos.mp
    rw [show k = z+4 by dsimp [z]; ring]
    ring_nf
    positivity
  · field_simp
    apply sub_nonneg.mp
    ring_nf
    positivity

theorem conditions_necessary (ha : H3) (h : OMA.R_oeis_a002387_R2_H2_R1.H4) :
    H1 ∧ H2 := by
  constructor
  · intro n k hn ho hk
    dsimp only
    intro hmid
    have hi := band_inside k (by exact_mod_cast (show 4 ≤ k by omega))
    by_contra! hle
    have hupper := lt_of_le_of_lt hle (lt_trans
      (lt_add_of_pos_right _ (by positivity)) hi.2.1)
    have hh : (harmonic k : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast h n k hn ho hk hmid hupper
    exact (ha k (by omega)).1.not_ge ((exp_le_exp.mpr (by linarith :
      2*((harmonic k : ℝ)-eulerMascheroniConstant) ≤
        2*((n : ℝ)-eulerMascheroniConstant))).trans hle)
  · intro n k hn ho hk
    dsimp only
    intro hlo hhi
    have hi := band_inside k (by exact_mod_cast (show 4 ≤ k by omega))
    exact h n k hn ho hk (hi.1.trans hlo).le (hhi.trans hi.2.1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a002387_R2_H2_R1.H4 := by
  intro h1 h2 h3 n k hn ho hk hmid _
  have hlo := h1 n k hn ho hk hmid
  have hs := h3 k (by omega)
  by_contra! hbad
  have hnr : (n : ℝ) < (harmonic k : ℝ) := by exact_mod_cast hbad
  have hhi := (exp_lt_exp.mpr (show 2*((n : ℝ)-eulerMascheroniConstant) <
      2*((harmonic k : ℝ)-eulerMascheroniConstant) by linarith)).trans hs.2
  exact hbad.not_ge (h2 n k hn ho hk hlo hhi)

end OMA.R_oeis_a002387_R2_H2_R1_H4_R1

