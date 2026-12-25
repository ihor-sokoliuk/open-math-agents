import OMAReductions.R_Erdos249_erdos_249_R1_H2_R1_H2_R1_H2_R1

/-!
# An affine bound for the integer tails

Counting only odd coprime residues bounds the second totient by k+1.
Thus the forcing is at most q(5k+1), giving the affine comparison
sequence q(15k+8)/9. Any positive excess grows at least fourfold.
-/
-- Credit: @ihor-sokoliuk

open scoped Nat
open Finset

theorem OMA.solution : OMA.R_Erdos249_erdos_249_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro q N D hN tail k hk
  have half (j : ℕ) : φ (2*j+2) ≤ j+1 := by
    let A := (range (2*j+2)).filter (fun a => (2*j+2).Coprime a)
    have odd (a : ℕ) (ha : a ∈ A) : Odd a := by
      exact Nat.coprime_two_left.mp
        (Nat.Coprime.of_dvd_left (show 2 ∣ 2*j+2 by omega) (mem_filter.mp ha).2)
    rw [Nat.totient_eq_card_coprime]
    apply le_trans _ (card_range (j+1)).le
    apply card_le_card_of_injOn (fun a => a/2)
    · intro a ha
      have := mem_range.mp (mem_filter.mp ha).1
      exact mem_range.mpr (show a/2 < j+1 by omega)
    · intro a ha b hb eq
      obtain ⟨x,hx⟩ := odd a ha
      obtain ⟨y,hy⟩ := odd b hb
      dsimp only at eq
      omega
  have force (j : ℕ) (hj : N ≤ j) :
      q * (2 * φ (2*j+1) + φ (2*j+2)) ≤ q * (5*j+1) := by
    apply Nat.mul_le_mul_left
    have := Nat.totient_lt (2*j+1) (by omega)
    have := half j
    omega
  by_contra bad
  have excess (i : ℕ) : q * (15*(k+i)+8) + 4^i ≤ 9 * D (k+i) := by
    induction i with
    | zero => simp only [Nat.add_zero,pow_zero]; omega
    | succ i ih =>
      have step := (tail (k+i) (by omega)).2
      have cap := force (k+i) (by omega)
      have eq : q * (15*(k+i+1)+8) + 9 * (q * (5*(k+i)+1)) =
          4 * (q * (15*(k+i)+8)) := by ring
      rw [← Nat.add_assoc, pow_succ]
      omega
  have hi := (tail (k+(k+4)) (by omega)).1
  have lo := excess (k+4)
  have eq : 4^(k+4) = 2^(k+(k+4))*16 := by
    calc
      _ = (2^2)^(k+4) := rfl
      _ = 2^(k+(k+4)+4) := by rw [← pow_mul, show 2*(k+4) = k+(k+4)+4 by omega]
      _ = _ := pow_add 2 (k+(k+4)) 4
  have : 0 < 2^(k+(k+4)) := by positivity
  omega

