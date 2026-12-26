import OMAReductions.R_oeis_a349942_R2
import Mathlib.NumberTheory.SumTwoSquares

/-! # A349942: the only ordinary quartic fiber

The primitive cutoff and the signed exceptional form are those of @StarrySky123123.
The obstruction on all remaining quartic fibers uses the sum-of-two-squares theorem.
-/
namespace OMA.R_oeis_a349942_R2_H2_R1

/-- Produce the signed witness from the arithmetic conditions on the one surviving fiber. -/
def H1 : Prop :=
  ∀ n x y b : ℕ, 2097152 ≤ n → ¬ 16 ∣ n →
    x^4+25*y^4+2*b^2=n →
    (b=0 ∨ ∀ p : ℕ, p.Prime → p ∣ b → p%4 ≠ 1) →
    (∀ X Y : ℕ, X^4+25*Y^4 ≤ n → (X,Y) ≠ (x,y) →
      let m := n-(X^4+25*Y^4)
      ∃ q ∈ m.primeFactors, q%4=3 ∧ ¬ Even (padicValNat q m)) →
    ∃ u v c : ℕ, ∃ t : ℤ, ¬ 5 ∣ c ∧
      (u:ℤ)^4 + (v:ℤ)^2 + ((c:ℤ)^2+3*t)^2 + ((c:ℤ)^2+4*t)^2 = n

/-- An exact criterion for the diagonal to be the only ordinary two-square representation. -/
def H2 : Prop :=
  ∀ b : ℕ, (∀ u v : ℕ, u^2+v^2=2*b^2 → u=v) ↔
    b=0 ∨ ∀ p : ℕ, p.Prime → p ∣ b → p%4 ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a349942_R2.H2 := by
  intro h crit n cutoff prim diag uniq
  obtain ⟨⟨x,y,b⟩,eq,only⟩ := uniq
  change x^4+25*y^4+2*b^2=n at eq
  apply h n x y b cutoff prim eq ((crit b).mp (fun u v e => diag x y u v (by omega)))
  intro X Y le other
  dsimp only
  by_contra! clear
  obtain ⟨u,v,huv⟩ := Nat.eq_sq_add_sq_iff.mpr clear
  have un := diag X Y u v (by omega)
  subst v
  have same := only (X,Y,u) (by change X^4+25*Y^4+2*u^2=n;omega)
  exact other (congrArg (fun z : ℕ × ℕ × ℕ => (z.1,z.2.1)) same)

end OMA.R_oeis_a349942_R2_H2_R1
