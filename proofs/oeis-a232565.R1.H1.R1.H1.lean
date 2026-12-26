import OMAReductions.R_oeis_a232565_R1_H1_R1

-- Credit: @ihor-sokoliuk
/-!
# Exact divisor test for an aligned progression

The coprime cancellation is valid for arbitrary divisors because every
term is odd. Two elementary bounds on the new power handle either sign
of the earlier difference.
-/

open OMA.R_oeis_a232565_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a232565_R1_H1_R1.H1 := by
  intro N k P hN hk hp hP F s r hr
  have oddS : Odd (F s) := odd_term _ _ hp (by omega)
  have oddT : Odd (F (s+r)) := odd_term _ _ hp (by omega)
  refine ⟨by obtain ⟨u, hu⟩ := oddS; omega, ?_, ?_⟩
  · have jump : N*(s+r) = N*s + N*r := Nat.mul_add _ _ _
    have nr : 0 < N*r := Nat.mul_pos hN hr
    have le : N ≤ N*r := Nat.le_mul_of_pos_right _ hr
    have hx := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show N+1 ≤ k+N*(s+r) by omega)
    have hy := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show k+N*s+1 ≤ k+N*(s+r) by omega)
    rw [pow_succ] at hx hy
    unfold F
    have cast (j : ℕ) : (2:ℤ)^j = ↑((2:ℕ)^j) := by norm_cast
    rw [cast (k+N*s), cast (k+N*(s+r)),
      Int.natAbs_natCast_sub_natCast_of_le (by omega : P ≤ 2^(k+N*(s+r)))]
    rcases le_total P (2^(k+N*s)) with le | le
    · rw [Int.natAbs_natCast_sub_natCast_of_le le]; omega
    · rw [Int.natAbs_natCast_sub_natCast_of_ge le]; omega
  · intro d hd
    refine ⟨?_, fun h => (transport N k P s r d h).mpr hd⟩
    intro hs
    have cop : Nat.Coprime d (2^(k+N*s)) :=
      (oddT.coprime_two_right.of_dvd_left hd).pow_right _
    have h := ((divisor_iff P _ d).mp hs).trans ((divisor_iff P _ d).mp hd).symm
    rw [Nat.mul_add, ← add_assoc, pow_add _ (k+N*s), pow_mul 2 N r] at h
    have hm : Nat.ModEq d 1 ((2^N)^r) :=
      Nat.ModEq.cancel_left_of_coprime cop (by simpa only [mul_one] using h)
    exact hm.dvd'
