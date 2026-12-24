import OMAReductions.R_oeis_a343326_R1_H2_R2_H1_R2

-- Credit: @ihor-sokoliuk

/-! # The single parity-selected target for A343326 -/

namespace OMA.Parity343326

lemma odd_square {x : ℕ} (hx : x%2 = 1) : x^2 ≡ 1 [MOD 8] := by
  change x^2 % 8 = 1 % 8
  rw [Nat.pow_mod]
  have h : x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 5 ∨ x%8 = 7 := by omega
  rcases h with h | h | h | h <;> rw [h]

lemma pair_mod (x y : ℕ) (h : y%2 = x%2) :
    (x^3 + 3*x*y^2)%8 = 4*(x%2) := by
  by_cases he : x%2 = 0
  · obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero he
    obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero (h.trans he)
    rw [he, ha, hb, show (2*a)^3 + 3*(2*a)*(2*b)^2 = 8*(a^3 + 3*a*b^2) by ring]
    simp
  · have hx := odd_square (show x%2 = 1 by omega)
    have hy := odd_square (show y%2 = 1 by omega)
    have hmod := (hx.mul_left x).add (hy.mul_left (3*x))
    change (x*x^2 + 3*x*y^2)%8 = (x*1 + 3*x*1)%8 at hmod
    rw [show x^3 = x*x^2 by ring, hmod]
    omega

lemma weighted_mod (x y : ℕ) (h : y%2 = x%2) :
    (3*x^3 + 9*x*y^2)%8 = 4*(x%2) := by
  rw [show 3*x^3 + 9*x*y^2 = 3*(x^3 + 3*x*y^2) by ring, Nat.mul_mod,
    pair_mod x y h]
  omega

end OMA.Parity343326

theorem OMA.solution : OMA.R_oeis_a343326_R1_H2_R2_H1_R2.H1 := by
  intro n A C u v hu hv
  have ha := OMA.Parity343326.weighted_mod A u hu
  have hc := OMA.Parity343326.pair_mod C v hv
  have he : 3*A^3 + C^3 + 9*A*u^2 + 3*C*v^2 =
      (3*A^3 + 9*A*u^2) + (C^3 + 3*C*v^2) := by ring
  rw [he]
  omega
