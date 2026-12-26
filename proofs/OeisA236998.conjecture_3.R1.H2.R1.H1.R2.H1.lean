import OMAReductions.R_OeisA236998_conjecture_3_R1_H2_R1_H1_R2

-- Credit: @ihor-sokoliuk
/-!
# Exact representation at a fixed base

Euler's product formula is unchanged on the prime support. After cancelling
the resulting square scale, the squarefree factor must divide the root.
-/

open OMA.R_OeisA236998_conjecture_3_R1_H2_R1_H1_R2

theorem OMA.solution : OMA.R_OeisA236998_conjecture_3_R1_H2_R1_H1_R2.H1 := by
  intro u v d t hu hv support hd ht eq m
  have same := support_eq u v hu hv support
  have tot : (u*v^2).totient = u.totient*v^2 := by
    have hp : 0 < ∏ p ∈ u.primeFactors, p :=
      Finset.prod_pos fun _ h => Nat.pos_of_mem_primeFactors h
    apply Nat.eq_of_mul_eq_mul_right hp
    have first := Nat.totient_mul_prod_primeFactors (u*v^2)
    rw [same] at first
    rw [first, mul_right_comm u.totient, Nat.totient_mul_prod_primeFactors]
    ring
  have scale : (u*v^2).totient = d*(t*v)^2 := by rw [tot, eq]; ring
  constructor
  · rintro ⟨lt, z, hz⟩
    rw [scale, ← pow_two] at hz
    have hdiv : (t*v)^2 ∣ z^2 := by
      rw [← hz, ← mul_assoc]
      exact dvd_mul_left _ _
    obtain ⟨y, rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdiv
    have core : (m-u*v^2)*d = y^2 := by
      apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (t*v)^2)
      rw [mul_assoc, hz, mul_pow (t*v), mul_comm]
    have dd : d ∣ y^2 := by rw [← core]; exact dvd_mul_left _ _
    obtain ⟨w, rfl⟩ := (hd.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp dd
    have gap : m-u*v^2 = d*w^2 := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd.ne_zero)
      rw [core]
      ring
    have hw : 0 < w := Nat.pos_of_ne_zero fun h => by rw [h] at gap; simp at gap; omega
    exact ⟨w, hw, by omega⟩
  · rintro ⟨w, hw, rfl⟩
    exact additive _ _ _ _ (by positivity) hw scale
