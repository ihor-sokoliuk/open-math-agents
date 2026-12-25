import OMAReductions.R_mse_1148543_R3

/-! # Prime powers in ordered Goldbach counts
The upper-tail hypotheses and unordered conclusion come from
@MBimrose's R3 for MSE 1148543. The convolution counts the first entry
of an ordered pair exactly once, without logarithmic weights. -/
namespace OMA.R_mse_1148543_R3_H1_R1

/-- A sufficient analytic lower bound. Separate exponent two from all
higher exponents in the allowance for proper prime powers. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → (p+2).Prime → 12 < p+(p+2) → 120000 ≤ p →
  let N := p+(p+2)
  let C := (Finset.range (N+1)).filter fun a => IsPrimePow a ∧ IsPrimePow (N-a)
  2*(Nat.sqrt N + Nat.nthRoot 3 N*(Nat.log 2 N-2))+2 < C.card

/-- Without a second distinct unordered prime pair, both orders of the
original pair and the proper-power error bound exhaust the count. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → (p+2).Prime → 12 < p+(p+2) → 120000 ≤ p →
  let N := p+(p+2)
  (¬∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q+r=N ∧ q≠p) →
  let C := (Finset.range (N+1)).filter fun a => IsPrimePow a ∧ IsPrimePow (N-a)
  C.card ≤ 2*(Nat.sqrt N + Nat.nthRoot 3 N*(Nat.log 2 N-2))+2

theorem main : H1 → H2 → OMA.R_mse_1148543_R3.H1 := by
  intro mass upper p hp ht h12 hcut
  by_contra h
  exact (mass p hp ht h12 hcut).not_ge (upper p hp ht h12 hcut h)

end OMA.R_mse_1148543_R3_H1_R1
