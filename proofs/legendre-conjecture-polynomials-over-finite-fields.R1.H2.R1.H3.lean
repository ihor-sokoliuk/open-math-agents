import OMAReductions.R_legendre_conjecture_polynomials_over_finite_fields_R1_H2_R1
import Mathlib

/-!
# Affine invariance of irreducibility in polynomial intervals
-/
-- Credit: @ihor-sokoliuk

open Polynomial

theorem OMA.solution : OMA.R_legendre_conjecture_polynomials_over_finite_fields_R1_H2_R1.H3 := by
  intro K _ m g a b ha
  let _ := invertibleOfNonzero ha
  let e := algEquivCMulXAddC a b
  let c := (a ^ m)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (pow_ne_zero m ha)
  have unit : IsUnit (C c ^ 2 : K[X]) := ((isUnit_iff_ne_zero.mpr hc).map C).pow 2
  have comp (p : K[X]) : e p = p.comp (C a * X + C b) := rfl
  have deg (p : K[X]) : (e p).degree = p.degree := by
    by_cases hp : p = 0
    · simp [hp]
    have hp' : e p ≠ 0 := fun h => hp (e.injective (h.trans (map_zero e).symm))
    rw [degree_eq_natDegree hp', degree_eq_natDegree hp, comp, natDegree_comp,
      natDegree_linear ha, mul_one]
  have move (r : K[X]) :
      ((C c ^ 2 * e r).degree < m ∧
       Irreducible ((C c * e g) ^ 2 + C c ^ 2 * e r)) ↔
      (r.degree < m ∧ Irreducible (g ^ 2 + r)) := by
    have heq : (C c * e g) ^ 2 + C c ^ 2 * e r = C c ^ 2 * e (g ^ 2 + r) := by
      rw [map_add, map_pow, mul_pow, mul_add]
    have hd : (C c ^ 2 * e r).degree = r.degree := by
      rw [← map_pow, degree_C_mul (pow_ne_zero 2 hc), deg]
    rw [hd, heq, irreducible_isUnit_mul unit, MulEquiv.irreducible_iff e]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨_, (move r).mpr hr⟩
  · rintro ⟨s, hs⟩
    obtain ⟨v, rfl⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp unit).surjective s
    obtain ⟨r, rfl⟩ := e.surjective v
    exact ⟨r, (move r).mp hs⟩
