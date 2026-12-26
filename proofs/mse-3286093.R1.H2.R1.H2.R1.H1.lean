import OMAReductions.R_mse_3286093_R1_H2_R1_H2_R1

-- Step mse-3286093.R1.H2.R1.H2.R1.H1
-- Credit: @ihor-sokoliuk

/-!
# Reducing the common exponent for units

The order modulo an odd prime divides both g and p−1. This identifies
the exponent to which the odd lifting-the-exponent lemma applies.
At 2, exactly one of the sum and difference of two odd units has
valuation one. Keep the other sign.
-/

theorem OMA.solution : OMA.R_mse_3286093_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_mse_3286093_R1_H2_R1_H2_R1.H1
  intro p g x y hp hd hg hy lt hx hy' e r
  by_cases hp2 : p = 2
  · subst p
    have he : e = 1 := by simp [e]
    rw [he, pow_one, pow_one]
    have hsub : 2 ∣ x - y := by omega
    have hlt := padicValNat.pow_two_sub_pow lt hsub hx hg.ne' (even_iff_two_dvd.mpr hd)
    have small : padicValNat 2 (x+y) ≤ 1 ∨ padicValNat 2 (x-y) ≤ 1 := by
      by_contra! h
      have h₁ : 2 ^ 2 ∣ x + y :=
        (padicValNat_dvd_iff_le (by omega : x + y ≠ 0)).mpr h.1
      have h₂ : 2 ^ 2 ∣ x - y :=
        (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt lt)).mpr h.2
      omega
    rcases small with h | h
    · left
      exact (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt lt)).mpr (by unfold r; omega)
    · right
      exact ⟨rfl, (padicValNat_dvd_iff_le (by omega : x + y ≠ 0)).mpr (by unfold r; omega)⟩
  have : Fact p.Prime := ⟨hp⟩
  left
  by_cases hdiv : p ∣ x ^ g - y ^ g
  · have nx : (x : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff x p).mp hx
    have ny : (y : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff y p).mp hy'
    have modg : (x : ZMod p) ^ g = (y : ZMod p) ^ g := by
      have hm := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left lt.le g)).mpr hdiv
      simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm.symm
    have ord : orderOf ((x : ZMod p) / y) ∣ e := by
      apply Nat.dvd_gcd
      · apply orderOf_dvd_of_pow_eq_one
        rw [div_pow, modg, div_self (pow_ne_zero _ ny)]
      · exact ZMod.orderOf_dvd_card_sub_one (div_ne_zero nx ny)
    have mode : (x : ZMod p) ^ e = (y : ZMod p) ^ e := by
      have h := orderOf_dvd_iff_pow_eq_one.mp ord
      rw [div_pow] at h
      exact (div_eq_one_iff_eq (pow_ne_zero _ ny)).mp h
    have he : 0 < e := Nat.gcd_pos_of_pos_left _ hg
    have le := Nat.pow_lt_pow_left lt he.ne'
    have hediv : p ∣ x ^ e - y ^ e := by
      apply (Nat.modEq_iff_dvd' le.le).mp
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_pow] using mode.symm
    have hu : ¬p ∣ x ^ e := fun h => hx (hp.dvd_of_dvd_pow h)
    let d := g / e
    have hed : e * d = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have dn : d ≠ 0 := by intro h; rw [h, mul_zero] at hed; omega
    have hlt := padicValNat.pow_sub_pow (hp.odd_of_ne_two hp2) le hediv hu dn
    rw [← pow_mul, ← pow_mul, hed] at hlt
    have hval : padicValNat p g = padicValNat p e + padicValNat p d := by
      exact (congrArg (padicValNat p) hed.symm).trans (padicValNat.mul he.ne' dn)
    exact (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt le)).mpr (by unfold r; omega)
  · simp [r, padicValNat.eq_zero_of_not_dvd hdiv]
