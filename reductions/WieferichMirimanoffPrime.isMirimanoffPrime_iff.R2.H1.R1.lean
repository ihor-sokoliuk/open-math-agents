import OMAReductions.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R2

/-! # A half-power test for @Ethant35's boundary branch -/
namespace OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R2_H1_R1
open Polynomial

def H1 : Prop := ∀ n : ℕ, 5 < n → n ≠ 1006002 → (n+1).Prime →
  ((n+1)%12=5 ∨ (n+1)%12=7) → orderOf (3 : ZMod (n+1))=n →
    ¬ ((n:ℤ)+1)^2 ∣ (3:ℤ)^(n/2)+1

def H2 : Prop := ∀ p : ℕ, 5 < p → p.Prime →
  (((p:ℤ)^2 ∣ eval 3 (cyclotomic (p-1) ℤ)) ↔
    (p%12=5 ∨ p%12=7) ∧ orderOf (3 : ZMod p)=p-1 ∧ (p:ℤ)^2 ∣ (3:ℤ)^((p-1)/2)+1)

theorem main : H1 → H2 → OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R2.H1 := by
  intro excl boundary n hn ne prime dvd
  have b := (boundary (n+1) (by omega) prime).mp (by simpa using dvd)
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at b
  exact excl n hn ne prime b.1 b.2.1 b.2.2

end OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R2_H1_R1
