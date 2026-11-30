import Mathlib

/-! The prime-coordinate version of Mahler's count for an irreducible binary
form of degree at least three. Both signs are counted. The normalized local
factors are all 1. The area is planar Lebesgue measure.
Source: https://mathoverflow.net/questions/235682
Contributed by @ihor-sokoliuk. -/

namespace OMA.S_mo_235682

open MeasureTheory Filter
open scoped Topology

abbrev BinaryForm := MvPolynomial (Fin 2) ℤ

noncomputable def value (F : BinaryForm) (w : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval₂ (Int.castRingHom ℝ) ![w.1, w.2] F

def region (F : BinaryForm) : Set (ℝ × ℝ) := {w | |value F w| ≤ 1}

def primePairs (F : BinaryForm) (Z : ℝ) : Set (ℤ × ℤ) :=
  {u | u.1.natAbs.Prime ∧ u.2.natAbs.Prime ∧ |value F ((u.1 : ℝ), (u.2 : ℝ))| ≤ Z}

theorem main :
    ∀ (F : BinaryForm) (d : ℕ), 3 ≤ d → F.IsHomogeneous d →
      Irreducible (MvPolynomial.map (Int.castRingHom ℚ) F) →
      (0 < volume (region F) ∧ volume (region F) ≠ ⊤) ∧
      (∀ Z : ℝ, 1 ≤ Z → (primePairs F Z).Finite) ∧
      Tendsto (fun Z : ℝ => ((primePairs F Z).ncard : ℝ) * (Real.log Z)^2 /
        ((d : ℝ)^2 * Z ^ (2 / (d : ℝ)))) atTop (𝓝 ((volume (region F)).toReal)) := by
  sorry

end OMA.S_mo_235682
