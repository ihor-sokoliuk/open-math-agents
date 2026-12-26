import OMAReductions.R_mse_95119_R1_H2_R1_H1_R1

-- Step mse-95119.R1.H2.R1.H1.R1.H1
-- Credit: @ihor-sokoliuk

/-- Split the modulus between the two linear factors. Since x is even these
factors are coprime, so no prime power gets split across the two sides. -/
theorem OMA.solution : OMA.R_mse_95119_R1_H2_R1_H1_R1.H1 := by
  intro C x y hc hx hy he hxy hs hn
  have hprod : C ∣ (x - 1) * (x + 1) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_mul, Nat.cast_sub hx, Nat.cast_add, Nat.cast_one]
    linear_combination hs
  obtain ⟨a, b, ha, hb, hab⟩ := dvd_mul.mp hprod
  have hac : a ∣ C := ⟨b, hab⟩
  have hbc : b ∣ C := ⟨a, hab.trans (mul_comm _ _)⟩
  have big : 1 < b := by
    by_contra! h
    interval_cases b
    · simp at hab
      omega
    · rw [mul_one] at hab
      have hd : C ∣ x - 1 := hab.symm ▸ ha
      have h0 := (ZMod.natCast_eq_zero_iff _ C).mpr hd
      rw [Nat.cast_sub hx, Nat.cast_one] at h0
      exact hn (sub_eq_zero.mp h0)
  have cop : a.Coprime b := by
    have h1 := (Nat.gcd_dvd_left a b).trans ha
    have h2 := (Nat.gcd_dvd_right a b).trans hb
    have hd : a.gcd b ∣ 2 := by
      rw [show 2 = x + 1 - (x - 1) by omega]
      exact Nat.dvd_sub h2 h1
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · exact h
    · rw [h] at h2
      obtain ⟨t, ht⟩ := he
      omega
  have hmod := (ZMod.natCast_eq_natCast_iff x y C).mp hxy
  refine ⟨a, b, hab.symm, big, cop, ha, ?_, hb, ?_⟩
  · exact (Nat.modEq_iff_dvd' hy).mp (((Nat.modEq_iff_dvd' hx).mpr ha).trans (hmod.of_dvd hac))
  · exact Nat.modEq_zero_iff_dvd.mp
      (((hmod.of_dvd hbc).symm.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hb))
