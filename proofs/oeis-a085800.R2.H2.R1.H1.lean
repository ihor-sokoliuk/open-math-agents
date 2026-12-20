import OMAReductions.R_oeis_a085800_R2_H2_R1

-- Credit: @ihor-sokoliuk

open Finset MvPolynomial

/-- Each determinant summand is a single monomial. The permutation
records which labelled coordinate received each exponent, and the minus
signs in the Vandermonde inputs contribute one common factor. -/
theorem OMA.solution : OMA.R_oeis_a085800_R2_H2_R1.H1 := by
  intro n d
  rw [Matrix.det_apply',coeff_sum]
  apply sum_congr rfl
  intro σ _
  let e := fun j : Fin n => (σ.symm j).val
  have hmon :
      (∏ i : Fin n, Matrix.vandermonde
          (fun j : Fin n => -(X j : MvPolynomial (Fin n) ℤ)) (σ i) i) =
      C (∏ i : Fin n, (-1 : ℤ)^i.val) * ∏ j : Fin n, X j ^ e j := by
    calc
      _ = ∏ i : Fin n, C ((-1 : ℤ)^i.val) * (X (σ i)) ^ i.val := by
        apply prod_congr rfl
        intro i _
        rw [Matrix.vandermonde_apply, map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]
      _ = C (∏ i : Fin n, (-1 : ℤ)^i.val) * ∏ i : Fin n, (X (σ i)) ^ i.val := by
        rw [prod_mul_distrib, map_prod]
      _ = _ := by
        congr 1
        simpa only [e,Equiv.symm_apply_apply] using
          Equiv.prod_comp σ (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ) ^ e i)
  have hσ : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) ℤ) = C (Equiv.Perm.sign σ : ℤ) := by
    simpa only [Int.cast_id] using
      (map_intCast (C : ℤ →+* MvPolynomial (Fin n) ℤ) (Equiv.Perm.sign σ : ℤ)).symm
  have hiff : d = Finsupp.indicator univ (fun i _ => e i) ↔ ∀ i, d (σ i) = i.val := by
    constructor
    · intro h i
      rw [h]
      simp [Finsupp.indicator_apply,e]
    · intro h
      ext i
      simpa [Finsupp.indicator_apply,e] using h (σ.symm i)
  rw [hmon,hσ,coeff_C_mul,coeff_C_mul,coeff_prod_X_pow]
  simp only [hiff]
  split <;> simp
