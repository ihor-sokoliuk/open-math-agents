import OMAReductions.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! # Modular subset tests for short denominator multiples
Generalizes the parent three-multiple clearing argument. -/
open Finset
namespace OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  let allowed := fun B x : ℕ => ∀ p k : ℕ, p.Prime → p ∣ x → B < (k+1)*p →
    ∃ T ⊆ Icc 1 k, x/p ∈ T ∧ p ∣ ∑ j ∈ T, (Icc 1 k).lcm id / j
  ∀ e B : ℕ, 1024 < e → Odd e → 3*2^e < B →
  let q := 2^e
  2*q+1 ≤ B → B < 4*q →
  ¬ (2*q-1).Prime → ¬ (2*q+1).Prime →
  (∀ p, 3 < p → 2*p < B → B < 3*p → p.Prime →
    ¬ (2*p-1).Prime ∧ ¬ (2*p+1).Prime) →
  (∀ p r : ℕ, 11 < p → p.Prime → 2*r+1 = 3*p →
    3*p ≤ B → B < 4*p → ¬ r.Prime) →
  ∀ R : Finset ℕ, (∀ d ∈ R, 2 ≤ d ∧ d ≤ B ∧ ¬ q ∣ d) →
  2*q-1 ∈ R → 2*q+1 ∈ R → B ∈ R →
  (∀ a ∈ R, ∀ b ∈ R, ∀ x, a ≤ x → x < b → x ∈ R ∨ x+1 ∈ R) →
  (∀ d ∈ R, ¬ 2^(e-1) ∣ d) →
  (∀ d ∈ R, allowed B d) →
  (∀ x, 2*q-1 ≤ x → x < B → allowed B x ∨ allowed B (x+1)) →
  let L := R.lcm id
  (∑ d ∈ R, L/d) ≠ L

def H2 : Prop :=
  let allowed := fun B x : ℕ => ∀ p k : ℕ, p.Prime → p ∣ x → B < (k+1)*p →
    ∃ T ⊆ Icc 1 k, x/p ∈ T ∧ p ∣ ∑ j ∈ T, (Icc 1 k).lcm id / j
  ∀ (R : Finset ℕ) (B : ℕ), (∀ d∈R, 0 < d ∧ d ≤ B) →
    (∑ d∈R, R.lcm id / d) = R.lcm id → ∀ d∈R, allowed B d

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  dsimp only [OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1]
  intro e B he hp window lo hi minus plus pairs triples R bounds left right top gap layer eq
  have loc := h2 R B (fun d hd => ⟨by have := (bounds d hd).1;omega,(bounds d hd).2.1⟩) eq
  apply h1 e B he hp window lo hi minus plus pairs triples R bounds left right top gap layer loc _ eq
  intro x a b
  exact (gap _ left B top x a b).imp (loc x) (loc (x+1))

end OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
