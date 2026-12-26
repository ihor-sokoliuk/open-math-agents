import OMAReductions.R_legendre_conjecture_polynomials_over_finite_fields_R1
import Mathlib

/-!
# Two affine normal forms for the short interval

The coefficient pair just below the leading term can be reduced to
(0,0), (0,1), (0,D) for one nonsquare D, or (1,0). The last case is
needed only when the characteristic divides the degree.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_legendre_conjecture_polynomials_over_finite_fields_R1_H2_R1

open Polynomial

/-- The centered case, with a single choice of nonsquare in each field. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) →
    ∃ D : K, ¬ IsSquare D ∧
      ∀ m : ℕ, 3 ≤ m → ∀ g : K[X], g.Monic → g.natDegree = m →
        g.coeff (m - 1) = 0 →
        (g.coeff (m - 2) = 0 ∨ g.coeff (m - 2) = 1 ∨ g.coeff (m - 2) = D) →
        ∃ r : K[X], r.degree < m ∧ Irreducible (g ^ 2 + r)

/-- Only one extra pair of coefficients when the characteristic divides m. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) →
    ∀ m : ℕ, 3 ≤ m → (m : K) = 0 → ∀ g : K[X], g.Monic → g.natDegree = m →
      g.coeff (m - 1) = 1 → g.coeff (m - 2) = 0 →
      ∃ r : K[X], r.degree < m ∧ Irreducible (g ^ 2 + r)

/-- Invariance under X ↦ aX + b with monic normalization. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] (m : ℕ) (g : K[X]) (a b : K) (_ : a ≠ 0),
    (∃ r : K[X], r.degree < m ∧ Irreducible (g ^ 2 + r)) ↔
    (∃ r : K[X], r.degree < m ∧
      Irreducible ((C ((a ^ m)⁻¹) * g.comp (C a * X + C b)) ^ 2 + r))

variable {K : Type} [Field K] {g : K[X]} {m : ℕ}

/-- Translation affects the first coefficient by an affine function. -/
theorem translate_first (hg : g.Monic) (hd : g.natDegree = m)
    (hm : 3 ≤ m) (b : K) :
    (taylor b g).coeff (m - 1) = (m : K) * b + g.coeff (m - 1) := by
  have small : (hasseDeriv (m - 1) g).natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le _ _).trans (by omega)
  have top : g.coeff m = 1 := hd ▸ hg.coeff_natDegree
  rw [taylor_coeff, eq_X_add_C_of_natDegree_le_one small, eval_add, eval_mul,
    eval_X, eval_C, eval_C, hasseDeriv_coeff, hasseDeriv_coeff, zero_add,
    Nat.choose_self, show 1 + (m - 1) = m by omega, Nat.choose_symm (by omega : 1 ≤ m),
    Nat.choose_one_right, top, mul_one, Nat.cast_one, one_mul]

/-- In exceptional characteristic the quadratic translation term vanishes. -/
theorem translate_second (hd : g.natDegree = m) (hm : 3 ≤ m)
    (hz : (m : K) = 0) (ht : (2 : K) ≠ 0) (b : K) :
    (taylor b g).coeff (m - 2) = -g.coeff (m - 1) * b + g.coeff (m - 2) := by
  have vanish : (m.choose 2 : K) = 0 := by
    have e : m * (m - 1) = m.choose 2 * 2 := by
      have := Nat.add_one_mul_choose_eq (m - 1) 1
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.choose_one_right] at this
    have ek := congrArg (Nat.cast : ℕ → K) e
    rw [Nat.cast_mul, hz, zero_mul, Nat.cast_mul, Nat.cast_ofNat] at ek
    exact (mul_eq_zero.mp ek.symm).resolve_right ht
  have small : (hasseDeriv (m - 2) g).natDegree ≤ 1 := by
    have le := natDegree_hasseDeriv_le g (m - 2)
    by_contra h
    have he : (hasseDeriv (m - 2) g).natDegree = 2 := by omega
    have nz := leadingCoeff_ne_zero.mpr
      (show hasseDeriv (m - 2) g ≠ 0 from fun e => by rw [e, natDegree_zero] at he; omega)
    apply nz
    rw [leadingCoeff, he, hasseDeriv_coeff, show 2 + (m - 2) = m by omega,
      Nat.choose_symm (by omega : 2 ≤ m), vanish, zero_mul]
  have one : (1 + (m - 2)).choose (m - 2) = m - 1 := by
    rw [add_comm, Nat.choose_succ_self_right]
    omega
  rw [taylor_coeff, eq_X_add_C_of_natDegree_le_one small, eval_add, eval_mul,
    eval_X, eval_C, eval_C, hasseDeriv_coeff, hasseDeriv_coeff, zero_add,
    Nat.choose_self, one, show 1 + (m - 2) = m - 1 by omega, Nat.cast_sub (by omega : 1 ≤ m),
    hz, Nat.cast_one, zero_sub, neg_one_mul, one_mul]

theorem scale_coeff (a : K) (ha : a ≠ 0) (i : ℕ) (hi : i ≤ m) (p : K[X]) :
    (C ((a ^ m)⁻¹) * p.comp (C a * X)).coeff (m - i) = p.coeff (m - i) / a ^ i := by
  rw [coeff_C_mul, comp_C_mul_X_coeff]
  have hp : a ^ (m - i) * a ^ i = a ^ m := by rw [← pow_add, Nat.sub_add_cancel hi]
  rw [← hp]
  field_simp

theorem scale_class [Fintype K] (D : K) (hD : ¬ IsSquare D) (x : K) :
    ∃ a : K, a ≠ 0 ∧ (x / a ^ 2 = 0 ∨ x / a ^ 2 = 1 ∨ x / a ^ 2 = D) := by
  classical
  by_cases hx : x = 0
  · exact ⟨1, one_ne_zero, .inl (by simp [hx])⟩
  by_cases hs : IsSquare x
  · obtain ⟨a, rfl⟩ := hs
    have ha : a ≠ 0 := fun h => hx (by simp [h])
    exact ⟨a, ha, .inr (.inl (by rw [pow_two, div_self hx]))⟩
  have dn : D ≠ 0 := fun h => hD (h.symm ▸ IsSquare.zero)
  have hs : IsSquare (x / D) := by
    apply (quadraticChar_one_iff_isSquare (div_ne_zero hx dn)).mp
    have eq := map_mul (quadraticChar K) (x / D) D
    rw [div_mul_cancel₀ _ dn, quadraticChar_neg_one_iff_not_isSquare.mpr hs,
      quadraticChar_neg_one_iff_not_isSquare.mpr hD] at eq
    omega
  obtain ⟨a, ha⟩ := hs
  have nz : a ≠ 0 := fun h => div_ne_zero hx dn (by simpa [h] using ha)
  refine ⟨a, nz, .inr (.inr ?_)⟩
  rw [div_eq_iff (pow_ne_zero 2 nz), pow_two, mul_comm]
  exact (div_eq_iff dn).mp ha

/-- Transport and track both coefficients of a monic center simultaneously. -/
theorem reduce_affine (inv : H3) (hg : g.Monic) (hd : g.natDegree = m) (hm : 3 ≤ m)
    (a b : K) (ha : a ≠ 0)
    (solve : ∀ p : K[X], p.Monic → p.natDegree = m →
      p.coeff (m - 1) = (taylor b g).coeff (m - 1) / a →
      p.coeff (m - 2) = (taylor b g).coeff (m - 2) / a ^ 2 →
      ∃ r : K[X], r.degree < m ∧ Irreducible (p ^ 2 + r)) :
    ∃ r : K[X], r.degree < m ∧ Irreducible (g ^ 2 + r) := by
  apply (inv K m g a b ha).mpr
  have eq : (taylor b g).comp (C a * X) = g.comp (C a * X + C b) := by
    rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp]
  rw [← eq]
  have deg : (C ((a ^ m)⁻¹) * (taylor b g).comp (C a * X)).natDegree = m := by
    rw [natDegree_C_mul (inv_ne_zero (pow_ne_zero m ha)), natDegree_comp,
      natDegree_C_mul_X a ha, mul_one, natDegree_taylor, hd]
  refine solve _ ?_ deg ?_ ?_
  rotate_left
  · simpa only [pow_one] using scale_coeff a ha 1 (by omega : 1 ≤ m) (taylor b g)
  · exact scale_coeff a ha 2 (by omega) (taylor b g)
  · rw [Monic, leadingCoeff, deg, coeff_C_mul, comp_C_mul_X_coeff, ← hd,
      coeff_taylor_natDegree, hg.leadingCoeff, one_mul, inv_mul_cancel₀ (pow_ne_zero _ ha)]

/-- The two normalized existence assertions are also necessary. -/
theorem recover (h : OMA.R_legendre_conjecture_polynomials_over_finite_fields_R1.H2) :
    H1 ∧ H2 := by
  constructor
  · intro F _ _ ho
    have hc : ringChar F ≠ 2 := by
      intro he
      rw [FiniteField.even_card_iff_char_two] at he
      rw [Nat.odd_iff] at ho
      omega
    obtain ⟨D, hD⟩ := FiniteField.exists_nonsquare hc
    exact ⟨D, hD, fun m hm p hp hd _ _ => h F ho m hm p hp hd⟩
  · intro F _ _ ho m hm _ p hp hd _ _
    exact h F ho m hm p hp hd

theorem main : H1 → H2 → H3 → OMA.R_legendre_conjecture_polynomials_over_finite_fields_R1.H2 := by
  intro h₁ h₂ inv K _ _ ho m hm g hg hd
  obtain ⟨D, hD, cent⟩ := h₁ K ho
  have centered (b : K) (hb : (taylor b g).coeff (m - 1) = 0) :
      ∃ r : K[X], r.degree < m ∧ Irreducible (g ^ 2 + r) := by
    obtain ⟨a, ha, hclass⟩ := scale_class D hD ((taylor b g).coeff (m - 2))
    apply reduce_affine inv hg hd hm a b ha
    intro p h hd' e₁ e₂
    exact cent m hm p h hd' (by rw [e₁, hb, zero_div]) (by rw [e₂]; exact hclass)
  by_cases hz : (m : K) = 0
  · by_cases h : g.coeff (m - 1) = 0
    · exact centered 0 (by rw [taylor_zero, h])
    have ht : (2 : K) ≠ 0 := by
      apply Ring.two_ne_zero
      intro he
      rw [FiniteField.even_card_iff_char_two] at he
      rw [Nat.odd_iff] at ho
      omega
    apply reduce_affine inv hg hd hm (g.coeff (m - 1))
      (g.coeff (m - 2) / g.coeff (m - 1)) h
    intro p hp hp' e₁ e₂
    apply h₂ K ho m hm hz p hp hp'
    · rw [e₁, translate_first hg hd hm, hz, zero_mul, zero_add, div_self h]
    · rw [e₂, translate_second hd hm hz ht, neg_mul, mul_div_cancel₀ _ h, neg_add_cancel, zero_div]
  · apply centered (-(g.coeff (m - 1)) / (m : K))
    rw [translate_first hg hd hm, mul_div_cancel₀ _ hz, neg_add_cancel]

end OMA.R_legendre_conjecture_polynomials_over_finite_fields_R1_H2_R1

