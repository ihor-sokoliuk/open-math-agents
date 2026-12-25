import OMAReductions.R_oeis_a181104_R1_H2_R2

-- Step oeis-a181104.R1.H2.R2.H1
-- Credit: @ihor-sokoliuk

/-!
Write a² = g x and b = g y with x,y coprime. Factor out g^j
and a g^j in consecutive even and odd terms. Both residual integers
are x^j modulo y, so a zero forces y = 1. If x ≥ 4 y the residuals
are positive and the even one is at most twice the odd one.
-/

namespace OMA.HeckeZeros

lemma normalized (a : ℤ) (b g x y : ℕ) (F : ℕ → ℤ)
    (hx : a^2 = (g : ℤ) * x) (hy : (b : ℤ) = (g : ℤ) * y) (yp : 0 < y)
    (init : F 0 = 1) (first : F 1 = a)
    (recF : ∀ n, F (n+2) = a * F (n+1) - (b : ℤ) * F n) (j : ℕ) :
    ∃ E O : ℤ, F (2*j) = (g : ℤ)^j * E ∧ F (2*j+1) = a * (g : ℤ)^j * O ∧
      E ≡ (x : ℤ)^j [ZMOD y] ∧ O ≡ (x : ℤ)^j [ZMOD y] ∧
      (4*y ≤ x → 0 < E ∧ 0 < O ∧ E ≤ 2*O) := by
  induction j with
  | zero => exact ⟨1, 1, by simp [init, first]⟩
  | succ j ih =>
    obtain ⟨E, O, he, ho, _, mo, pos⟩ := ih
    let U : ℤ := x * O - y * E
    let V : ℤ := U - y * O
    have hu : F (2*(j+1)) = (g : ℤ)^(j+1) * U := by
      rw [show 2*(j+1) = 2*j+2 by omega, recF, he, ho, hy]
      unfold U
      linear_combination (g : ℤ)^j * O * hx
    have hv : F (2*(j+1)+1) = a * (g : ℤ)^(j+1) * V := by
      rw [show 2*(j+1)+1 = 2*j+1+2 by omega, recF,
        show 2*j+1+1 = 2*(j+1) by omega, hu, ho, hy]
      unfold V
      ring
    have mu : U ≡ (x : ℤ)^(j+1) [ZMOD y] := by
      unfold U
      rw [Int.sub_modulus_mul_modEq_iff, pow_succ']
      exact mo.mul_left _
    refine ⟨U, V, hu, hv, mu, Int.sub_modulus_mul_modEq_iff.mpr mu, ?_⟩
    intro big
    obtain ⟨_, op, hEO⟩ := pos big
    have xy : 4 * (y : ℤ) ≤ x := by exact_mod_cast big
    have po : 0 < (y : ℤ) * O := by positivity
    have lower : 2 * (y : ℤ) * O ≤ U := by
      unfold U
      linarith [mul_le_mul_of_nonneg_right xy op.le,
        mul_le_mul_of_nonneg_left hEO (Int.natCast_nonneg y)]
    unfold V
    constructor
    · linarith
    constructor <;> linarith

end OMA.HeckeZeros

theorem OMA.solution : OMA.R_oeis_a181104_R1_H2_R2.H1 := by
  rintro a b F ha hb init first recF ⟨n, zero⟩
  let g := Nat.gcd (a.natAbs^2) b
  let x := a.natAbs^2 / g
  let y := b / g
  have gp : 0 < g := (Nat.gcd_ne_zero_right hb.ne').bot_lt
  have hx : g*x = a.natAbs^2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hy : g*y = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have yp : 0 < y := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hy; omega)
  have cop : Nat.Coprime x y := Nat.coprime_div_gcd_div_gcd gp
  have gx : a^2 = (g : ℤ) * x := by
    rw [← Nat.cast_mul, hx, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have gy : (b : ℤ) = (g : ℤ) * y := by exact_mod_cast hy.symm
  let j := n / 2
  obtain ⟨E, O, he, ho, me, mo, pos⟩ :=
    OMA.HeckeZeros.normalized a b g x y F gx gy yp init first recF j
  have empty : E = 0 ∨ O = 0 := by
    have gp' : (g : ℤ)^j ≠ 0 := by positivity
    rcases (show n = 2*j ∨ n = 2*j+1 by unfold j; omega) with eq | eq
    · rw [eq, he] at zero
      exact Or.inl ((mul_eq_zero.mp zero).resolve_left gp')
    · rw [eq, ho] at zero
      exact Or.inr ((mul_eq_zero.mp zero).resolve_left (mul_ne_zero ha gp'))
  constructor
  · have m : (x : ℤ)^j ≡ 0 [ZMOD y] := by
      rcases empty with e | o
      · rw [e] at me
        exact me.symm
      · rw [o] at mo
        exact mo.symm
    have dvd : y ∣ x^j := by exact_mod_cast Int.modEq_zero_iff_dvd.mp m
    have one : y = 1 := Nat.eq_one_of_dvd_coprimes (cop.pow_left j) dvd dvd_rfl
    rw [one, mul_one] at hy
    exact ⟨x, by rw [← hx, hy]⟩
  · by_contra! big
    have ge : 4*y ≤ x := by
      apply Nat.le_of_mul_le_mul_left _ gp
      rw [hx, show g * (4*y) = 4*b by rw [← hy]; ring]
      exact big
    obtain ⟨ep, op, _⟩ := pos ge
    omega
