import OMAReductions.R_oeis_a117896_R1_H2_R1
import Mathlib

/-!
# Gcd normalization and prime support of the difference of two powers
-/
-- Credit: @ihor-sokoliuk

theorem OMA.solution : OMA.R_oeis_a117896_R1_H2_R1.H2 := by
  intro a b i j ha hb h
  let g := Nat.gcd (a ^ i) (b ^ j)
  let x := a ^ i / g
  let z := b ^ j / g
  let y := z - x
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (pow_pos ha i)
  have ex : g * x = a ^ i := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ez : g * z = b ^ j := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hx : 0 < x := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at ex
    exact (pow_pos ha i).ne ex
  have hxz : x < z := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_left g hle
    rw [ex, ez] at hmul
    exact h.not_ge hmul
  have hy : 0 < y := Nat.sub_pos_of_lt hxz
  have he : x + y = z := Nat.add_sub_of_le hxz.le
  have hc : Nat.Coprime x z := Nat.coprime_div_gcd_div_gcd hg
  refine ⟨x, y, z, hx, hy, he, Nat.coprime_self_add_right.mp (he.symm ▸ hc), ex, ez, ?_⟩
  have hn : a * b * y ≠ 0 := by positivity
  apply (Nat.prod_primeFactors_dvd_iff hn).mpr
  intro p hp
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  refine Nat.mem_primeFactors.mpr ⟨hprime, ?_, hn⟩
  rcases hprime.dvd_mul.mp hd with hxy | hz
  · rcases hprime.dvd_mul.mp hxy with hpx | hpy
    · have hpa : p ∣ a ^ i := ex ▸ dvd_mul_of_dvd_right hpx g
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hprime.dvd_of_dvd_pow hpa) b) y
    · exact dvd_mul_of_dvd_right hpy _
  · have hpb : p ∣ b ^ j := ez ▸ dvd_mul_of_dvd_right hz g
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hprime.dvd_of_dvd_pow hpb) a) y

