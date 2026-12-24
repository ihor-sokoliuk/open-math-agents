import OMAReductions.R_oeis_a282863_R1_H2_R2

-- Credit: @ihor-sokoliuk

/-- Evenness of the difference and then of the root gives the exact integral midpoint form. -/
theorem OMA.solution : OMA.R_oeis_a282863_R1_H2_R2.H1 := by
  intro n
  constructor
  · rintro ⟨x, y, z, w, hn, m, hm⟩
    have dv : (2 : ℤ) ∣ ((y : ℤ) - z) ^ 3 :=
      ⟨2 * m ^ 2 - 36 * (x : ℤ) ^ 3, by linarith⟩
    obtain ⟨d, hd⟩ := Int.prime_two.dvd_of_dvd_pow dv
    let u := (y + z) / 2
    have hy : (y : ℤ) = (u : ℤ) + d := by dsimp [u]; omega
    have hz : (z : ℤ) = (u : ℤ) - d := by dsimp [u]; omega
    rw [hd] at hm
    have he : 2 * (9 * (x : ℤ) ^ 3 + d ^ 3) = m ^ 2 := by linarith
    obtain ⟨t, ht⟩ := Int.prime_two.dvd_of_dvd_pow (show (2 : ℤ) ∣ m ^ 2 from ⟨_, he.symm⟩)
    rw [ht] at he
    refine ⟨x, u, w, d, t, by omega, ?_, by linarith⟩
    rw [hn]
    zify
    rw [hy, hz, sq_abs]
    ring
  · rintro ⟨x, u, w, d, t, hd, hn, ht⟩
    let y := ((u : ℤ) + d).toNat
    let z := ((u : ℤ) - d).toNat
    have hy : (y : ℤ) = (u : ℤ) + d := by dsimp [y]; omega
    have hz : (z : ℤ) = (u : ℤ) - d := by dsimp [z]; omega
    refine ⟨x, y, z, w, ?_, 2 * t, ?_⟩
    · rw [hn]
      zify
      rw [hy, hz, sq_abs]
      ring
    · rw [hy, hz]
      linarith
