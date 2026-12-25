import OMAReductions.R_Transcendental_transcendental_catalanConstant_R1_H1_R1
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Polynomial.UniqueFactorization

-- Reduction Transcendental.transcendental_catalanConstant.R1.H1.R1.H1.R1 of the translation test.
-- Credit: @ihor-sokoliuk
-- The period pair and translation substitution are adapted from
-- https://github.com/lefttosolve2/open-math-agents/pull/284554

/-!
The prescribed unit step can be replaced by a single positive return,
depending on the relation. Only irreducible relations with a simple
first-coordinate root have to be tested. The conclusion in fact extends
to the whole horizontal complex line, without using the dilation test.
-/

namespace OMA.R_Transcendental_transcendental_catalanConstant_R1_H1_R1_H1_R1

open MvPolynomial

/-- A nontrivial horizontal specialization with a root at the given point
produces a relation with a simple last root on the forward orbit.
The new relation may be a partial derivative of the original one. -/
def H1 : Prop :=
  ∀ L D : ℂ, D ≠ 0 → ∀ P : MvPolynomial (Fin 2) ℚ, aeval ![L, D] P = 0 →
    (∃ z : ℂ, aeval ![z, D] P ≠ 0) →
    ∃ (Q : MvPolynomial (Fin 2) ℚ) (k : ℕ),
      aeval ![L + k * D, D] Q = 0 ∧
      aeval ![L + k * D, D] (pderiv 0 Q) ≠ 0 ∧
      ∀ j : ℕ, k < j → aeval ![L + j * D, D] Q ≠ 0

/-- One positive return for each irreducible simple relation at the original pair. -/
def H2 : Prop :=
  let L : ℂ := -(Real.pi : ℂ)^2 / 48 + Complex.I * (catalanConstant : ℂ)
  let D : ℂ := -4 * (Real.pi : ℂ)^2
  ∀ P : MvPolynomial (Fin 2) ℚ, Irreducible P → aeval ![L, D] P = 0 →
    aeval ![L, D] (pderiv 0 P) ≠ 0 →
    ∃ m : ℕ, 0 < m ∧ aeval ![L + m * D, D] P = 0

/-- Iterated rational shear, evaluated after substitution. -/
lemma eval_shear (L D : ℂ) (k : ℕ) (Q : MvPolynomial (Fin 2) ℚ) :
    aeval ![L, D] (aeval (![X 0 + C (k : ℚ) * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ) Q) =
      aeval ![L + k * D, D] Q := by
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun v : Fin 2 → ℂ => aeval v Q)
  funext i
  fin_cases i <;> simp

lemma pderiv_shear (k : ℕ) (Q : MvPolynomial (Fin 2) ℚ) :
    pderiv 0 (aeval (![X 0 + C (k : ℚ) * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ) Q) =
      aeval (![X 0 + C (k : ℚ) * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ) (pderiv 0 Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, pderiv_mul, map_add, hp, aeval_X]
    fin_cases i <;> simp

/-- A simple root of a product comes from a simple root of a factor.
A positive return of that factor is a return of the product. -/
lemma return_of_irreducible (L D : ℂ)
    (h : ∀ P : MvPolynomial (Fin 2) ℚ, Irreducible P → aeval ![L, D] P = 0 →
      aeval ![L, D] (pderiv 0 P) ≠ 0 →
      ∃ m : ℕ, 0 < m ∧ aeval ![L + m * D, D] P = 0)
    (P : MvPolynomial (Fin 2) ℚ) :
    aeval ![L, D] P = 0 → aeval ![L, D] (pderiv 0 P) ≠ 0 →
      ∃ m : ℕ, 0 < m ∧ aeval ![L + m * D, D] P = 0 := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu =>
    intro e
    exact ((hu.map (aeval ![L, D])).ne_zero e).elim
  | mul a i _ hi ih =>
    intro e hd
    rw [map_mul, mul_eq_zero] at e
    rw [pderiv_mul, map_add, map_mul, map_mul] at hd
    rcases e with ei | ea
    · obtain ⟨m, hm, hret⟩ := h i hi ei (fun h0 => hd (by rw [h0, ei]; ring))
      exact ⟨m, hm, by rw [map_mul, hret, zero_mul]⟩
    · obtain ⟨m, hm, hret⟩ := ih ea (fun h0 => hd (by rw [h0, ea]; ring))
      exact ⟨m, hm, by rw [map_mul, hret, mul_zero]⟩

/-- Apply recurrence at the original pair to the shear of a last-root
witness. Positivity ensures that the resulting root is strictly later. -/
theorem horizontal (last : H1) (L D : ℂ) (hD : D ≠ 0)
    (h : ∀ P : MvPolynomial (Fin 2) ℚ, Irreducible P → aeval ![L, D] P = 0 →
      aeval ![L, D] (pderiv 0 P) ≠ 0 →
      ∃ m : ℕ, 0 < m ∧ aeval ![L + m * D, D] P = 0)
    (P : MvPolynomial (Fin 2) ℚ) (hP : aeval ![L, D] P = 0) (z : ℂ) :
    aeval ![z, D] P = 0 := by
  by_contra hz
  obtain ⟨Q, k, e, hd, hlast⟩ := last L D hD P hP ⟨z, hz⟩
  obtain ⟨m, hm, ret⟩ := return_of_irreducible L D h
    (aeval (![X 0 + C (k : ℚ) * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ) Q)
    (by rw [eval_shear]; exact e) (by rw [pderiv_shear, eval_shear]; exact hd)
  rw [eval_shear, show L + (m : ℂ) * D + k * D = L + (↑(k + m) : ℂ) * D by
    push_cast
    ring] at ret
  exact hlast (k + m) (by omega) ret

theorem main : H1 → H2 → OMA.R_Transcendental_transcendental_catalanConstant_R1_H1_R1.H1 := by
  intro last h
  let L : ℂ := -(Real.pi : ℂ)^2 / 48 + Complex.I * (catalanConstant : ℂ)
  let D : ℂ := -4 * (Real.pi : ℂ)^2
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hD : D ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hpi)
  intro P hp
  exact horizontal last L D hD h P hp (L + D)

theorem equivalent (last : H1) : H2 ↔ OMA.R_Transcendental_transcendental_catalanConstant_R1_H1_R1.H1 := by
  refine ⟨main last, ?_⟩
  intro h P _ hp _
  exact ⟨1, by decide, by simpa using h P hp⟩

end OMA.R_Transcendental_transcendental_catalanConstant_R1_H1_R1_H1_R1
