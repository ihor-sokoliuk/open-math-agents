import OMAReductions.R_oeis_a217157_R3_H1_R1_H2_R2

-- Step oeis-a217157.R3.H1.R1.H2.R2.H1
-- Credit: @ihor-sokoliuk

/-! The remainder beyond the linear term has two factors of the place value.
After division by one such factor, the other still vanishes modulo ten. -/

namespace OMA.DecimalLift

lemma second_order (u a b k : ℕ) :
    ∃ t : ℕ, (u + a*b)^(k+1) =
      u^(k+1) + b * ((k+1) * u^k * a + b*t) := by
  induction k with
  | zero => exact ⟨0, by ring⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨(k+1) * u^k * a^2 + t * (u + a*b), ?_⟩
    rw [pow_succ (u + a*b) (k+1), ht]
    ring

end OMA.DecimalLift

theorem OMA.solution : OMA.R_oeis_a217157_R3_H1_R1_H2_R2.H1 := by
  intro u a r k hr hk
  obtain _ | k := k
  · omega
  obtain ⟨t, ht⟩ := OMA.DecimalLift.second_order u a (10^r) k
  rw [ht, Nat.add_mul_div_left _ _ (by positivity), Nat.succ_sub_one, ← add_assoc]
  obtain ⟨s, hs⟩ : 10 ∣ (10 : ℕ)^r := dvd_pow_self _ (by omega)
  rw [show 10^r * t = 10 * (s*t) by rw [hs, mul_assoc], Nat.add_mul_mod_self_left]
