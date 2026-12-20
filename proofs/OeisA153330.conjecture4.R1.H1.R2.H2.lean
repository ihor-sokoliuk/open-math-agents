import OMAReductions.R_OeisA153330_conjecture4_R1_H1_R2

/-!
# Neighboring powers of six for the forbidden gaps

Credit: @ihor-sokoliuk

A finite certificate brackets each power of two between consecutive powers of six,
with the endpoints contracted by a factor 3/2. Monotonicity handles all shifts.
-/

namespace CollatzResidue

lemma brackets : ∀ d ∈ ({2,4,7,9,11,12,14,17,19,22,27} : Finset ℕ),
    ∃ r ∈ Finset.range 11, 3 * 6^r ≤ 2 * 2^d ∧ 3 * 2^d ≤ 2 * 6^(r+1) := by
  decide

lemma shifted {d r : ℕ} (lo : 3 * 6^r ≤ 2 * 2^d) (hi : 3 * 2^d ≤ 2 * 6^(r+1))
    (a b : ℕ) : 3 * 6^b ≤ 2 * (2^d * 6^a) ∨ 3 * (2^d * 6^a) ≤ 2 * 6^b := by
  by_cases e : b ≤ r + a
  · left
    calc
      _ ≤ 3 * 6^(r+a) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) e)
      _ = (3 * 6^r) * 6^a := by rw [pow_add,mul_assoc]
      _ ≤ (2 * 2^d) * 6^a := Nat.mul_le_mul_right _ lo
      _ = _ := by rw [mul_assoc]
  · right
    calc
      _ = (3 * 2^d) * 6^a := by rw [mul_assoc]
      _ ≤ (2 * 6^(r+1)) * 6^a := Nat.mul_le_mul_right _ hi
      _ = 2 * 6^(r+1+a) := by rw [pow_add _ (r+1) a,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

end CollatzResidue

theorem OMA.solution : OMA.R_OeisA153330_conjecture4_R1_H1_R2.H2 := by
  intro d a b hd
  obtain ⟨r,_,lo,hi⟩ := CollatzResidue.brackets d hd
  exact CollatzResidue.shifted lo hi a b

