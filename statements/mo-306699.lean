import Mathlib

/-! Recognition of matrices with positive principal minors is coNP-complete
for binary rational input (Coxson). This explicit reduction shows that the
promise of positive real eigenvalues in MO 306699 preserves the difficulty:
the output has only eigenvalue 1. Its size doubles, and computing it uses
one rational matrix inverse, determinant and matrix products. See
https://mathoverflow.net/questions/306699 and G. E. Coxson, Mathematical
Programming 64 (1994), 173–178.
Credit: @ihor-sokoliuk -/
namespace OMA.S_mo_306699
noncomputable section
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def IsP (M : Matrix ι ι ℚ) : Prop :=
  ∀ s : Finset ι, 0 < (M.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det

def cayley (M : Matrix ι ι ℚ) : Matrix ι ι ℚ := (M-1)*(M+1)⁻¹

def doubled (H : Matrix ι ι ℚ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ :=
  1 + (fromRows H (-H)) * (fromCols (1 : Matrix ι ι ℚ) (1 : Matrix ι ι ℚ))

def output (M : Matrix ι ι ℚ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ :=
  doubled (if 0 < (M+1).det then cayley M else 1)

theorem main : ∀ (n : ℕ) (M : Matrix (Fin (n+1)) (Fin (n+1)) ℚ),
    (output M - 1)^2 = 0 ∧
    (output M).charpoly = (Polynomial.X - 1) ^ (2*(n+1)) ∧
    (IsP (output M) ↔ IsP M) := by
  sorry

end
end OMA.S_mo_306699
