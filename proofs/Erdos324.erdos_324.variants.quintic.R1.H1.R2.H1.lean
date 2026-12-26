import OMAReductions.R_Erdos324_erdos_324_variants_quintic_R1_H1_R2

-- Credit: @ihor-sokoliuk
/-!
# The omitted term in a signed sum of four fifth powers

The quotient at a prime divisor of the total sum reduces to five
times the fourth power of the omitted term.
-/

namespace OMA.R_Erdos324_erdos_324_variants_quintic_R1_H1_R2

-- Related declaration: fifth_power_injective
-- https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/Erdos324.erdos_324.variants.quintic.R1.H2.R1.lean#L17-L34
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/230866
-- Here we apply the coprime-power bijection on the group of units.
theorem injective_five {p : ℕ} (hp : p.Prime) (hr : p % 5 ≠ 1) :
    Function.Injective (fun z : ZMod p => z^5) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hc : (Nat.card (ZMod p)ˣ).Coprime 5 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units,Nat.coprime_comm,
      (by decide : Nat.Prime 5).coprime_iff_not_dvd]
    rintro ⟨k,hk⟩
    have := hp.two_le
    exact hr (by rw [show p = 5*k+1 by omega]; simp)
  intro a b h
  change a^5 = b^5 at h
  by_cases ha : a = 0
  · subst a
    symm
    simpa using h.symm
  by_cases hb : b = 0
  · subst b
    simpa using h
  have u : Units.mk0 a ha = Units.mk0 b hb :=
    hc.pow_left_bijective.injective (Units.ext (by simpa using h))
  exact congrArg Units.val u

theorem triple (a b c : ℤ) :
    (a+b+c)^5 - (a^5+b^5+c^5) =
      5*(a+b)*(a+c)*(b+c)*(a^2+b^2+c^2+a*b+a*c+b*c) := by
  ring

end OMA.R_Erdos324_erdos_324_variants_quintic_R1_H1_R2

open OMA.R_Erdos324_erdos_324_variants_quintic_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos324_erdos_324_variants_quintic_R1_H1_R2.H1 := by
  intro a b c d eq D N ne
  let z := a+b+c
  let R := z^4-z^3*d+z^2*d^2-z*d^3+d^4
  have diff : N = z^5 - (-d)^5 := by
    unfold N z
    rw [← triple]
    linear_combination -eq
  have fac : N = D*R := by
    rw [diff]
    change z^5 - (-d)^5 = (z+d)*R
    unfold R
    ring
  have div : D ∣ N := ⟨R,fac⟩
  refine ⟨div,?_⟩
  intro p hp hr
  let _ : Fact p.Prime := ⟨hp⟩
  have first : (p : ℤ) ∣ N ↔ (p : ℤ) ∣ D := by
    refine ⟨?_,fun h => h.trans div⟩
    intro h
    rw [diff,← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    push_cast at h
    have hd : (z : ZMod p) = -(d : ZMod p) :=
      injective_five hp hr (sub_eq_zero.mp h)
    change (p : ℤ) ∣ z+d
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,hd,neg_add_cancel]
  have extra (h : (p : ℤ) ∣ D) : (p : ℤ) ∣ R ↔ (p : ℤ) ∣ 5*d := by
    change (p : ℤ) ∣ z+d at h
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add] at h
    have hd : (z : ZMod p) = -(d : ZMod p) := eq_neg_of_add_eq_zero_left h
    have ev : (R : ZMod p) = 5*(d : ZMod p)^4 := by
      unfold R
      push_cast
      rw [hd]
      ring
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,ev,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp [mul_eq_zero]
  refine ⟨first,?_⟩
  rw [fac,mul_dvd_mul_iff_left ne]
  constructor
  · intro h
    have hd := first.mp (show (p : ℤ) ∣ N by rw [fac]; exact dvd_mul_of_dvd_right h _)
    exact ⟨hd,(extra hd).mp h⟩
  rintro ⟨hd,h⟩
  exact (extra hd).mpr h
