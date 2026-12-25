import OMAReductions.R_Transcendental_transcendental_catalanConstant_R1_H1_R1_H1_R1

-- Step Transcendental.transcendental_catalanConstant.R1.H1.R1.H1.R1.H1
-- Credit: @ihor-sokoliuk

open MvPolynomial

namespace OMA.HorizontalRoots

lemma specialize_eval (D z : ℂ) (P : MvPolynomial (Fin 2) ℚ) :
    (aeval ![Polynomial.X, Polynomial.C D] P).eval z = aeval ![z, D] P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

lemma specialize_derivative (D : ℂ) (P : MvPolynomial (Fin 2) ℚ) :
    Polynomial.derivative (aeval ![Polynomial.X, Polynomial.C D] P) =
      aeval ![Polynomial.X, Polynomial.C D] (pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [Polynomial.derivative_mul, hp] <;> ring

/-- A nonzero specialization can only meet the forward ray finitely often.
Choose the largest hit. If it is multiple, the derivative is a nonzero
specialization of strictly smaller degree that still meets the ray. -/
theorem simple_last (L D : ℂ) (hD : D ≠ 0) (d : ℕ) (P : MvPolynomial (Fin 2) ℚ)
    (hdeg : (aeval ![Polynomial.X, Polynomial.C D] P).natDegree = d)
    (hne : aeval ![Polynomial.X, Polynomial.C D] P ≠ 0)
    (hit : ∃ k : ℕ, aeval ![L + k * D, D] P = 0) :
    ∃ (Q : MvPolynomial (Fin 2) ℚ) (k : ℕ),
      aeval ![L + k * D, D] Q = 0 ∧
      aeval ![L + k * D, D] (pderiv 0 Q) ≠ 0 ∧
      ∀ j : ℕ, k < j → aeval ![L + j * D, D] Q ≠ 0 := by
  induction d using Nat.strong_induction_on generalizing P with
  | h d ih =>
    let F : Polynomial ℂ := aeval ![Polynomial.X, Polynomial.C D] P
    let x : ℕ → ℂ := fun k => L + k * D
    have inj : Function.Injective x := by
      intro i j eq
      exact_mod_cast mul_right_cancel₀ hD (add_left_cancel eq)
    let S := {k : ℕ | aeval ![L + k * D, D] P = 0}
    have fin : S.Finite := by
      apply ((Polynomial.finite_setOfPred_isRoot (p := F) hne).preimage inj.injOn).subset
      intro i hi
      change F.eval (x i) = 0
      unfold F
      rw [specialize_eval]
      exact hi
    obtain ⟨k, hk, hmax⟩ := Set.exists_max_image S id fin hit
    by_cases hd : aeval ![L + k * D, D] (pderiv 0 P) = 0
    · have hpos : F.natDegree ≠ 0 := by
        intro hz
        have hc := Polynomial.eq_C_of_natDegree_eq_zero hz
        have ev : F.eval (x k) = 0 := (specialize_eval D (x k) P).trans hk
        rw [hc, Polynomial.eval_C] at ev
        exact hne (hc.trans (by rw [ev, Polynomial.C_0]))
      apply ih F.derivative.natDegree ((Polynomial.natDegree_derivative_lt hpos).trans_eq hdeg)
        (pderiv 0 P)
      · rw [← specialize_derivative]
      · rw [← specialize_derivative]
        exact Polynomial.derivative_ne_zero.mpr hpos
      · exact ⟨k, hd⟩
    · exact ⟨P, k, hk, hd, fun j hj hj' => (not_le_of_gt hj) (hmax j hj')⟩

end OMA.HorizontalRoots

theorem OMA.solution : OMA.R_Transcendental_transcendental_catalanConstant_R1_H1_R1_H1_R1.H1 := by
  rintro L D hD P hp ⟨z, hz⟩
  apply OMA.HorizontalRoots.simple_last L D hD _ P rfl
  · intro e
    apply hz
    rw [← OMA.HorizontalRoots.specialize_eval, e, Polynomial.eval_zero]
  · exact ⟨0, by simpa using hp⟩
