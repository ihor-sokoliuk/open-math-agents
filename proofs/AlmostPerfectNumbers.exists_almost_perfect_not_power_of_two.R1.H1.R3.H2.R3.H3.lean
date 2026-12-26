import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3_H2_R3
import Mathlib

/-!
# The divisor sieve

Compare [Shnoudi, Lemma 11.18](https://ai.vixra.org/pdf/2610.0070v1.pdf).
An inverse square for 2 gives a square for 2, and the allowed residues
multiply within the same two classes.
-/
-- Credit: @ihor-sokoliuk

private theorem prime_residue {p s z w : ℕ} (hp : p.Prime)
    (eq : 1 + z*s = 2*w^2) (dvd : p ∣ s) : p % 8 = 1 ∨ p % 8 = 7 := by
  have dv := dvd_mul_of_dvd_right dvd z
  have ne : p ≠ 2 := by
    intro h
    rw [h] at dv
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  have hz : ((z*s : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  have e := congrArg (fun n : ℕ => (n : ZMod p)) eq
  rw [Nat.cast_add, hz, add_zero, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at e
  apply (ZMod.exists_sq_eq_two_iff ne).mp
  refine ⟨2 * (w : ZMod p), ?_⟩
  calc
    (2 : ZMod p) = 2 * 1 := (mul_one _).symm
    _ = 2 * (2 * (w : ZMod p)^2) := by rw [← e]
    _ = _ := by ring

theorem OMA.solution : OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R3_H2_R3.H3 := by
  intro s z w eq
  apply induction_on_primes
  · intro h
    have := zero_dvd_iff.mp h
    rw [this, mul_zero] at eq
    omega
  · intro _
    exact Or.inl rfl
  intro p a hp ih h
  have l := prime_residue hp eq ((dvd_mul_right p a).trans h)
  have r := ih ((dvd_mul_left a p).trans h)
  simp only [Nat.mul_mod p a]
  rcases l with l | l <;> rcases r with r | r <;> rw [l, r] <;> decide

