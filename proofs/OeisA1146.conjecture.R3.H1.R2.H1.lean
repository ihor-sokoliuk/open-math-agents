import OMAReductions.R_OeisA1146_conjecture_R3_H1_R2

-- Credit: @ihor-sokoliuk

/-- The upper and lower valuation estimates both follow from the 2-adic
lifting-the-exponent formula for b^(4l) - 1. -/
theorem OMA.solution : OMA.R_OeisA1146_conjecture_R3_H1_R2.H1 := by
  intro a b l hb ho hl hsize D
  have bound (n : ℕ) (hn : 0 < n) (h : n ≤ 2 ^ a) : padicValNat 2 n ≤ a :=
    (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
      ((Nat.le_of_dvd hn pow_padicValNat_dvd).trans h)
  have hn : 4 * l ≠ 0 := by omega
  have he : Even (4 * l) := even_iff_two_dvd.mpr (by omega)
  have hval := padicValNat.pow_two_sub_one hb ho.not_two_dvd_nat hn he
  have low := padicValNat.pow_two_sub_one_ge hb ho.not_two_dvd_nat hn he
  have hnval : padicValNat 2 (4 * l) = 2 + padicValNat 2 l := by
    rw [padicValNat.mul (by decide : 4 ≠ 0) hl.ne']
    rw [show 4 = 2 ^ 2 by rfl, padicValNat.prime_pow]
  have hnle := bound (4 * l) (by omega) hsize.le
  have hpos : 1 < b ^ (4 * l) := one_lt_pow₀ hb hn
  have heq (u : ℕ) : (b ^ 4) ^ l ≡ 1 [MOD 2 ^ u] ↔
      u ≤ padicValNat 2 (b ^ (4 * l) - 1) := by
    rw [← pow_mul, Nat.ModEq.comm, Nat.modEq_iff_dvd' hpos.le,
      padicValNat_dvd_iff_le (by omega)]
  refine ⟨pow_dvd_pow 2 (by omega : 4 + padicValNat 2 l ≤ 4 * a),
    (heq _).mpr (by omega), ?_⟩
  intro hbsmall h
  have hi := (heq _).mp h
  have hu := bound (b + 1) (by omega) (by omega)
  have hv := bound (b - 1) (by omega) (by omega)
  omega
