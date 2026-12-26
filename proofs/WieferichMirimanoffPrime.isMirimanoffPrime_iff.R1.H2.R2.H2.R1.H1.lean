import OMAReductions.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R2_H2_R1

-- Credit: @ihor-sokoliuk

/-! # A Stirling expansion with nonnegative remainder

For a cut at degree k, the omitted terms of the rising factorial
form a natural multiple of x^k. The recurrence uses two neighboring
cuts of the preceding row and requires no division, even for x=0. -/

namespace OMA.StirlingTruncation

open Finset

def low (n x k : ℕ) : ℕ :=
  ∑ j ∈ range k, Nat.stirlingFirst (n+1) (j+1) * x^j

lemma step (n x k : ℕ) :
    low (n+1) x (k+1) = (n+1) * low n x (k+1) + x * low n x k := by
  have split (j : ℕ) :
      Nat.stirlingFirst (n+1+1) (j+1) * x^j =
        (n+1) * (Nat.stirlingFirst (n+1) (j+1) * x^j) +
          Nat.stirlingFirst (n+1) j * x^j := by
    rw [Nat.stirlingFirst_succ_succ (n+1) j, add_mul, mul_assoc]
  unfold low
  rw [sum_congr rfl (fun j _ => split j), sum_add_distrib, ← mul_sum]
  congr 1
  rw [sum_range_succ', Nat.stirlingFirst_succ_zero, zero_mul, add_zero, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

lemma base (x k : ℕ) : low 0 x (k+1) = 1 := by
  have zero (j : ℕ) : Nat.stirlingFirst (0+1) (j+1+1) = 0 :=
    Nat.stirlingFirst_eq_zero_of_lt (by omega)
  rw [low, sum_range_succ']
  simp only [zero, zero_mul, sum_const_zero, zero_add, pow_zero, mul_one,
    Nat.stirlingFirst_one_right, Nat.factorial_zero]

lemma expansion (n x k : ℕ) :
    ∃ r : ℕ, (x+1).ascFactorial n = low n x k + x^k * r := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact ⟨1, by simp [low]⟩
    | succ k => exact ⟨0, by simp [base]⟩
  | succ n ih =>
    cases k with
    | zero => exact ⟨(x+1).ascFactorial (n+1), by simp [low]⟩
    | succ k =>
      obtain ⟨r,hr⟩ := ih k
      obtain ⟨s,hs⟩ := ih (k+1)
      refine ⟨(n+1)*s+r, ?_⟩
      rw [Nat.ascFactorial_succ, step]
      calc
        _ = (n+1)*(x+1).ascFactorial n + x*(x+1).ascFactorial n := by ring
        _ = (n+1)*(low n x (k+1) + x^(k+1)*s) + x*(low n x k + x^k*r) :=
          congrArg₂ Nat.add (congrArg ((n+1) * ·) hs) (congrArg (x * ·) hr)
        _ = _ := by ring

end OMA.StirlingTruncation

theorem OMA.solution : OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R2_H2_R1.H1 := by
  intro n x k
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  exact OMA.StirlingTruncation.expansion n x k
