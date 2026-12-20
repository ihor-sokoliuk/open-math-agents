import OMAReductions.R_oeis_a352632_R1_H2_R1_H2_R1

-- Credit: @ihor-sokoliuk

open Finset

/-- Round the lower endpoint using p/q ≥ 1/√2 before subtracting it.
The strict inequality for the next square saves one integer endpoint. -/
theorem OMA.solution : OMA.R_oeis_a352632_R1_H2_R1_H2_R1.H1 := by
  intro p q m hp hpq hratio
  have hsmall : 2 * (m / 2).sqrt ^ 2 ≤ m := by
    have := Nat.sqrt_le' (m / 2)
    omega
  have hlarge : m < (m.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' m
  have hsq : (q * (m / 2).sqrt) ^ 2 < (p * (m.sqrt + 1)) ^ 2 := by
    rw [mul_pow,mul_pow]
    calc
      _ ≤ 2 * p ^ 2 * (m / 2).sqrt ^ 2 := Nat.mul_le_mul_right _ hratio
      _ = p ^ 2 * (2 * (m / 2).sqrt ^ 2) := by ring
      _ < p ^ 2 * (m.sqrt + 1) ^ 2 :=
        Nat.mul_lt_mul_of_pos_left (hsmall.trans_lt hlarge) (pow_pos hp _)
  have hlt : q * (m / 2).sqrt < p * (m.sqrt + 1) := by
    by_contra! h
    exact hsq.not_ge (Nat.pow_le_pow_left h _)
  have hupper := hlt.trans_le (Nat.mul_le_mul_right (m.sqrt + 1) hpq)
  have hle := Nat.sqrt_le_sqrt (Nat.div_le_self m 2)
  rw [Nat.card_Ioc]
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (hp.trans_le hpq), Nat.sub_mul, Nat.succ_eq_add_one,
    show m.sqrt - (m / 2).sqrt + 1 = m.sqrt + 1 - (m / 2).sqrt by omega,
    Nat.sub_mul, mul_comm (m.sqrt + 1) q, mul_comm (m / 2).sqrt q]
  omega
