import OMAReductions.R_oeis_a069056_R1

/-! # A depth bound for the two-adic obstruction in A069056
The support expansion follows @kasugan0-haruka's R1. This test fixes its depth and has a constructive converse. -/
namespace OMA.R_oeis_a069056_R1_H1_R2

/-- The budget is exceeded by the specified depth for every exponent. -/
def H1 : Prop := ∀ c : ℕ, 2 < c →
  let step := fun P : Finset ℕ => P ∪ P.biUnion (fun p => (p^c-1).primeFactors)
  let P := step^[c+1] {2}
  2^(c+1) ∣ ∏ p ∈ P, (p^c-1)

/-- A deficient final budget gives a witness with the original residue and support restrictions;
every such witness forces a deficient budget. -/
def H2 : Prop := ∀ c : ℕ, 2 < c →
  let step := fun P : Finset ℕ => P ∪ P.biUnion (fun p => (p^c-1).primeFactors)
  let P := step^[c+1] {2}
  (¬ 2^(c+1) ∣ ∏ p ∈ P, (p^c-1)) ↔
    ∃ n : ℕ, 1 < n ∧ n%4=2 ∧ (∀ k : ℕ, n ≠ 2^k) ∧ OMA.S_oeis_a069056.S c n ∣ (n:ℤ)^c

theorem main : H1 → H2 → OMA.R_oeis_a069056_R1.H1 := by
  intro all eq c n hc hn mod np dvd
  exact (eq c hc).mpr ⟨n,hn,mod,np,dvd⟩ (all c hc)

end OMA.R_oeis_a069056_R1_H1_R2
