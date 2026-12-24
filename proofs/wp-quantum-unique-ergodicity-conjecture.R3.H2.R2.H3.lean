import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R3_H2_R2

/-!
# Trace domination for a symmetric matrix

Cauchy–Schwarz bounds the squared absolute quadratic form by the form
of the square. Iterate, then apply Cauchy–Schwarz to each row. The sum
of the squared row norms is the trace of the square by symmetry.
-/
-- Credit: @ihor-sokoliuk

open scoped Matrix

theorem OMA.solution : OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H2_R2.H3 := by
  intro N A hA x hx r
  have cs (y : Fin N → ℝ) : |x ⬝ᵥ y| ^ 2 ≤ y ⬝ᵥ y := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
    rw [hx, one_mul] at h
    rw [sq_abs]
    simpa only [dotProduct, sq] using h
  have step (B : Matrix (Fin N) (Fin N) ℝ) (hb : B.IsSymm) :
      |x ⬝ᵥ (B *ᵥ x)| ^ 2 ≤ |x ⬝ᵥ ((B ^ 2) *ᵥ x)| := by
    have he := Matrix.dotProduct_transpose_mulVec B x (B *ᵥ x)
    rw [hb.eq, Matrix.mulVec_mulVec, ← sq] at he
    rw [he]
    exact (cs _).trans (le_abs_self _)
  have iterate (k : ℕ) :
      |x ⬝ᵥ (A *ᵥ x)| ^ (2 ^ k : ℕ) ≤ |x ⬝ᵥ ((A ^ (2 ^ k : ℕ)) *ᵥ x)| := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) ih 2).trans (step _ (hA.pow _))
  let B := A ^ (2 ^ r : ℕ)
  have hb : B.IsSymm := hA.pow _
  rw [pow_succ, pow_mul, pow_mul]
  apply (pow_le_pow_left₀ (by positivity) (iterate r) 2).trans
  apply (cs (B *ᵥ x)).trans
  change ((B *ᵥ x) ⬝ᵥ (B *ᵥ x)) ≤ (B ^ 2).trace
  rw [dotProduct, sq, Matrix.trace]
  apply Finset.sum_le_sum
  intro i _
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B i) x
  rw [hx, mul_one] at h
  change (B i ⬝ᵥ x) * (B i ⬝ᵥ x) ≤ (B * B) i i
  rw [← sq, Matrix.mul_apply]
  apply h.trans
  apply Finset.sum_le_sum
  intro j _
  rw [hb.apply i j, sq]

