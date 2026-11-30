import Mathlib

/-! A quantitative instance of the reported shell phenomenon for the actual
infinite series. The pair of terms n=1410 and 2192 predicts a regular polygon.
Each vertex has a unique nearby zero. The original asks for an explanation and
does not prescribe an asymptotic notion of shell.
Source: https://mathoverflow.net/questions/437857
Credit: @ihor-sokoliuk -/
namespace OMA.S_mo_437857
noncomputable section
open Complex

/-- Lean indexes primes starting at zero. -/
def primeSeries (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ (Nat.nth Nat.Prime n - (n + 1)) / (Nat.factorial (n+1) : ℂ)

def shellRadius : ℝ :=
  ((Nat.factorial 2192 : ℝ) / (Nat.factorial 1410 : ℝ)) ^ (1 / 6814 : ℝ)

def center (k : Fin 6814) : ℂ :=
  (shellRadius : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ) * (2*(k.val : ℂ)+1) / 6814)

/-- Each logarithmic disk contains exactly one zero of the infinite function. -/
theorem main : ∀ k : Fin 6814, ∃! w : ℂ,
    ‖w‖ < (1 / 136280 : ℝ) ∧ primeSeries (center k * Complex.exp w) = 0 := by
  sorry

end
end OMA.S_mo_437857
