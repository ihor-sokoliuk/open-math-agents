import OMAReductions.R_wpc_four_prime_squares_R1_H2_R1_H1_R1

-- Credit: @ihor-sokoliuk
/-!
# Counting ordered representations

Averaging over six choices of a first pair avoids divisions by the
orbit sizes of repeated primes. Each successful tuple has total weight
two and every first-pair sum over the full box is the same.
-/

open Finset OMA.R_wpc_four_prime_squares_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_wpc_four_prime_squares_R1_H2_R1_H1_R1.H1 := by
  unfold H1
  intro P prime m B
  let W := fun t : ℕ => if t%240=50 then (if t=50 then 2 else 1) else 0
  let F := fun p q r s : ℕ =>
    if p^2+q^2+(r^2+s^2)=240*m+220 then W (p^2+q^2) else 0
  have point (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P)
      (r : ℕ) (hr : r ∈ P) (s : ℕ) (hs : s ∈ P) :
      2 * (if p^2+q^2+r^2+s^2 = 240*m+220 then 1 else 0) =
      F p q r s + F r s p q + (F p r q s + F q s p r) + (F p s q r + F q r p s) := by
    unfold F
    by_cases h : p^2+q^2+r^2+s^2 = 240*m+220
    · rw [if_pos h, if_pos (by omega), if_pos (by omega), if_pos (by omega),
        if_pos (by omega), if_pos (by omega), if_pos (by omega), mul_one]
      exact (six_pairs _ _ _ _ (square_cases (prime _ hp).1 (prime _ hp).2)
        (square_cases (prime _ hq).1 (prime _ hq).2)
        (square_cases (prime _ hr).1 (prime _ hr).2)
        (square_cases (prime _ hs).1 (prime _ hs).2) (by omega)).symm
    rw [if_neg h, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  let T := fun f : ℕ → ℕ → ℕ → ℕ → ℕ =>
    ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, ∑ s ∈ P, f p q r s
  have e : 2 * (∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, ∑ s ∈ P,
      if p^2+q^2+r^2+s^2 = 240*m+220 then 1 else 0) = 6 * T F := by
    refine Eq.trans ?_ (symmetrize P F)
    simp only [mul_sum]
    exact sum_congr rfl fun p hp => sum_congr rfl fun q hq =>
      sum_congr rfl fun r hr => sum_congr rfl fun s hs => point p hp q hq r hr s hs
  have factor : T F = ∑ k ∈ range (m+1), (if k=0 then 2 else 1) *
      B (240*k+50) * B (240*(m-k)+170) := factor_pairs P m
  rw [factor] at e
  omega
