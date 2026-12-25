import OMAReductions.R_mo_429059_R1_H2_R1

-- Credit: @ihor-sokoliuk

/-! # Pair counts for the empirical discrepancy in MO 429059

Use the empirical marginals and odd cutoff of @kimihiro64's parent
reduction. The square expansion gives three coefficient sums, for
common incidences of ordered pairs, individual rows, and the model.
Degrees zero and one cancel exactly. The insertion rule only needs
coefficients up to the chosen cutoff. -/

namespace OMA.R_mo_429059_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- Adding one column updates positive degrees using only the current
and immediately preceding coefficients. -/
lemma coeff_insert (P : Finset ℕ) (w : ℕ → ℝ) (p i : ℕ) (hp : p ∉ P) :
    let F := ∏ q ∈ P, (1 + Polynomial.C (w q) * Polynomial.X)
    (∏ q ∈ insert p P, (1 + Polynomial.C (w q) * Polynomial.X)).coeff (i+1) =
      F.coeff (i+1) + w p * F.coeff i := by
  dsimp only
  rw [prod_insert hp, add_mul, one_mul, mul_assoc, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]

lemma coeff_zero (P : Finset ℕ) (w : ℕ → ℝ) :
    (∏ q ∈ P, (1 + Polynomial.C (w q) * Polynomial.X)).coeff 0 = 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [prod_insert hp, add_mul, one_mul, mul_assoc, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, ih]
    simp

/-- Exact identity for any finite table, including empty populations and
columns of frequency zero. Pairs include equal rows. -/
def H1 : Prop :=
  ∀ (R : ℕ → ℕ → Prop) [DecidableRel R] (A P : Finset ℕ) (k : ℕ),
    let g := fun p => ((A.filter fun n => R n p).card : ℝ) / A.card
    let E := fun w : ℕ → ℝ => ∑ i ∈ Icc 2 k,
      (∏ p ∈ P, (1 + Polynomial.C (w p) * Polynomial.X)).coeff i
    (∑ S ∈ P.powerset.filter (fun S ↦ S.card ≤ k),
      (((A.filter fun n ↦ ∀ p ∈ S, R n p).card : ℝ) -
        A.card * ∏ p ∈ S, g p) ^ 2 / (∏ p ∈ S, g p)) =
    (∑ n ∈ A, ∑ l ∈ A, E (fun p => if R n p ∧ R l p then (g p)⁻¹ else 0)) -
      2 * A.card * (∑ n ∈ A, E (fun p => if R n p then 1 else 0)) +
      (A.card : ℝ)^2 * E g

/-- The remaining estimate has no sum over subsets. -/
def H2 : Prop :=
  ∃ X₀ : ℕ, ∀ X ≥ X₀,
    let y := Real.exp (Real.log (X : ℝ) / Real.log (Real.log (4 * X + 1 : ℝ)))
    let z := ⌈Real.exp ((Real.log (4 * X + 1 : ℝ)) ^ ((1 : ℝ) / 4))⌉₊
    let A := (Finset.Icc X (2 * X)).filter fun n ↦
      ∀ p : ℕ, p.Prime → p ∣ n * (2 * n + 1) → (p : ℝ) ≤ y
    let P := (Finset.range z).filter Nat.Prime
    let g := fun p : ℕ ↦ ((A.filter fun n ↦ p ∣ n * (2 * n + 1)).card : ℝ) / A.card
    let V := ∏ p ∈ P, (1 - g p)
    let k := 2 * Nat.sqrt (Nat.log2 X) + 1
    let R := fun n p : ℕ => p ∣ n * (2*n+1)
    let E := fun w : ℕ → ℝ => ∑ i ∈ Icc 2 k,
      (∏ p ∈ P, (1 + Polynomial.C (w p) * Polynomial.X)).coeff i
    (∑ n ∈ A, ∑ l ∈ A, E (fun p => if R n p ∧ R l p then (g p)⁻¹ else 0)) -
      2 * A.card * (∑ n ∈ A, E (fun p => if R n p then 1 else 0)) +
      (A.card : ℝ)^2 * E g ≤ (A.card : ℝ)^2 * V^3 / 16

theorem necessary (identity : H1) (bound : OMA.R_mo_429059_R1_H2_R1.H2) : H2 := by
  obtain ⟨B,hB⟩ := bound
  refine ⟨B, ?_⟩
  intro X hx
  let y := Real.exp (Real.log (X : ℝ) / Real.log (Real.log (4 * X + 1 : ℝ)))
  let z := ⌈Real.exp ((Real.log (4 * X + 1 : ℝ)) ^ ((1 : ℝ) / 4))⌉₊
  let A := (Finset.Icc X (2 * X)).filter fun n ↦
    ∀ p : ℕ, p.Prime → p ∣ n * (2 * n + 1) → (p : ℝ) ≤ y
  let P := (Finset.range z).filter Nat.Prime
  let k := 2 * Nat.sqrt (Nat.log2 X) + 1
  have eq := identity (fun n p => p ∣ n * (2*n+1)) A P k
  apply eq.ge.trans
  convert! hB X hx using 1 <;> congr!

theorem main : H1 → H2 → OMA.R_mo_429059_R1_H2_R1.H2 := by
  rintro identity ⟨B,hB⟩
  refine ⟨B, ?_⟩
  intro X hx
  let y := Real.exp (Real.log (X : ℝ) / Real.log (Real.log (4 * X + 1 : ℝ)))
  let z := ⌈Real.exp ((Real.log (4 * X + 1 : ℝ)) ^ ((1 : ℝ) / 4))⌉₊
  let A := (Finset.Icc X (2 * X)).filter fun n ↦
    ∀ p : ℕ, p.Prime → p ∣ n * (2 * n + 1) → (p : ℝ) ≤ y
  let P := (Finset.range z).filter Nat.Prime
  let k := 2 * Nat.sqrt (Nat.log2 X) + 1
  have eq := identity (fun n p => p ∣ n * (2*n+1)) A P k
  convert! eq.le.trans (hB X hx) using 1 <;> congr!

end OMA.R_mo_429059_R1_H2_R1_H2_R1
