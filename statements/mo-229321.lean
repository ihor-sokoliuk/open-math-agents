import Mathlib

/-!
The normalized-angle question in https://mathoverflow.net/questions/229321.
At a good prime of residue cardinality q the Frobenius polynomial is
X² − a X + q with |a| ≤ 2√q.  The test below applies in particular to CM
curves.  Its explicit example is the reduction of the j=1728 curve y²=x³−x
at 5, a split prime in the CM field Q(i).
-/

namespace OMA.S_mo_229321

open NumberField

def RootUnity (u : ℂ) : Prop := ∃ d : ℕ, 0 < d ∧ u ^ d = 1

noncomputable def normalized (q : ℕ) (α : ℂ) : ℂ := α / (Real.sqrt q : ℝ)

def curveFive : WeierstrassCurve (ZMod 5) := ⟨0, 0, 0, -1, 0⟩

/-- The unique point at infinity plus the affine solutions. -/
noncomputable def pointsFive : ℕ := 1 + Nat.card
  {P : ZMod 5 × ZMod 5 // curveFive.toAffine.Equation P.1 P.2}

noncomputable def traceFive : ℤ := 5 + 1 - (pointsFive : ℤ)

theorem main :
    (∀ (q : ℕ) (a : ℤ) (α : ℂ), 0 < q → a^2 ≤ 4 * (q : ℤ) →
      α^2 - (a : ℂ)*α + (q : ℂ) = 0 →
      (RootUnity (normalized q α) ↔ (q : ℤ) ∣ a^2)) ∧
    (∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
      (π γ : 𝓞 K), Module.finrank ℚ K = 2 → Ideal.span {π} = Ideal.span {γ} →
        ∃ u : (𝓞 K)ˣ, IsOfFinOrder u ∧ π * (u : 𝓞 K) = γ) ∧
    (pointsFive = 8 ∧ traceFive = -2 ∧
      ∀ α : ℂ, α^2 - (traceFive : ℂ)*α + 5 = 0 →
        ¬RootUnity (normalized 5 α)) := by
  sorry

end OMA.S_mo_229321



