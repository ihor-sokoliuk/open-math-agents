import OMAReductions.R_mo_203667_R1_H2_R1
import Mathlib

-- Step mo-203667.R1.H2.R1.H1
-- Credit: @ihor-sokoliuk

/-!
A nonzero finite-type ring over the integers has a maximal ideal.
Its residue field is finite as a module over the integers by the
Jacobson-ring form of Zariski's lemma. The contraction of the zero
ideal of that field is maximal in the integers and hence nonzero,
so the field is finite over a finite quotient of the integers.
-/

namespace FiniteResidue

private lemma jacobson_int : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases hp : P = ⊥
  · subst P
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨u,hu⟩ := Ideal.mem_jacobson_bot.mp hx 3
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num at hu ⊢ <;> omega
  · have : P.IsMaximal := Ring.HasFiniteQuotients.maximalOfPrime hp
    exact Ideal.jacobson_eq_self_of_isMaximal

lemma finite_field_of_finite_type (F : Type) [Field F] [Algebra.FiniteType ℤ F] :
    Finite F := by
  let := jacobson_int
  have := finite_of_finite_type_of_isJacobsonRing ℤ F
  let M : Ideal F := ⊥
  let J := Ideal.under ℤ M
  have : M.IsMaximal := by unfold M; infer_instance
  have : J.IsMaximal := Ideal.IsMaximal.under ℤ M
  have hJ : J ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField ‹J.IsMaximal› Int.not_isField
  have : Finite (ℤ ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ
  have : Module.Finite (ℤ ⧸ J) (F ⧸ M) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Finite (F ⧸ M) := Module.finite_of_finite (ℤ ⧸ J)
  exact Finite.of_injective (Ideal.Quotient.mk M) (RingHom.injective _)

end FiniteResidue

open FiniteResidue in
theorem OMA.solution : OMA.R_mo_203667_R1_H2_R1.H1 := by
  intro R _ _ _
  obtain ⟨M,hM⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field M
  have ht : Algebra.FiniteType ℤ (R ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ M) (Ideal.Quotient.mk_surjective)
  exact ⟨M,hM,@finite_field_of_finite_type (R ⧸ M) (Ideal.Quotient.field M) ht⟩
