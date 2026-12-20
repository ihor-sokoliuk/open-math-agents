import OMAReductions.R_oeis_a087707_R1_H2_R2_H1_R1_H2_R1_H2_R1

/-!
Credit: @ihor-sokoliuk. Subtracting equal digit paths eliminates their
inhomogeneous terms. Adding complementary paths has the same effect after
the change of variable S = 2*(x+y)+3. Both calculations are finite.
-/

namespace OMA.BinaryCollision

lemma same (L : ℕ) (x y d e : ℕ → ℕ)
    (sx : ∀ r < L, 3*x (r+1) = 5*x r + d r)
    (sy : ∀ r < L, 3*y (r+1) = 5*y r + e r)
    (eq : ∀ r < L, d r = e r) :
    3^L*x L + 5^L*y 0 = 3^L*y L + 5^L*x 0 := by
  induction L with
  | zero => simp [add_comm]
  | succ L ih =>
    have prev := ih (fun r hr => sx r (by omega)) (fun r hr => sy r (by omega))
      (fun r hr => eq r (by omega))
    have h : 3*x (L+1) + 5*y L = 3*y (L+1) + 5*x L := by
      rw [sx L (by omega), sy L (by omega), eq L (by omega)]
      ring
    rw [pow_succ, pow_succ]
    nlinarith only [congrArg (fun z : ℕ => 5*z) prev, congrArg (fun z : ℕ => 3^L*z) h]

lemma complementary (L : ℕ) (x y d e : ℕ → ℕ)
    (sx : ∀ r < L, 3*x (r+1) = 5*x r + d r)
    (sy : ∀ r < L, 3*y (r+1) = 5*y r + e r)
    (eq : ∀ r < L, d r + e r = 3) :
    3^L*(2*(x L+y L)+3) = 5^L*(2*(x 0+y 0)+3) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have prev := ih (fun r hr => sx r (by omega)) (fun r hr => sy r (by omega))
      (fun r hr => eq r (by omega))
    have h : 3*(2*(x (L+1)+y (L+1))+3) = 5*(2*(x L+y L)+3) := by
      have a := sx L (by omega)
      have b := sy L (by omega)
      have c := eq L (by omega)
      omega
    rw [pow_succ, pow_succ]
    nlinarith only [congrArg (fun z : ℕ => 5*z) prev, congrArg (fun z : ℕ => 3^L*z) h]

end OMA.BinaryCollision

theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro L x y d e sx sy hit
  have cop : Nat.Coprime (3^L) (5^L) :=
    ((by decide : Nat.Coprime 3 5).pow_left L).pow_right L
  rcases hit with equal | comp
  · left
    apply Nat.ModEq.cancel_left_of_coprime cop
    have h := OMA.BinaryCollision.same L x y d e sx sy equal
    calc
      5^L*x 0 ≡ 3^L*y L + 5^L*x 0 [MOD 3^L] := Nat.ModEq.modulus_mul_add.symm
      _ = 3^L*x L + 5^L*y 0 := h.symm
      _ ≡ 5^L*y 0 [MOD 3^L] := Nat.ModEq.modulus_mul_add
  · right
    apply cop.dvd_of_dvd_mul_left
    exact ⟨2*(x L+y L)+3, (OMA.BinaryCollision.complementary L x y d e sx sy comp).symm⟩
