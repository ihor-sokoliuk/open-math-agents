import OMAReductions.R_oeis_a092816_R1

-- Credit: @ihor-sokoliuk

/-!
The lower estimate of reductions/oeis-a092816.R1.lean
is equivalent to a linear lower estimate with the same constant for
the sum of squared logarithms. The comparison is uniform over all
sets of positive integers strictly below n.
-/

namespace OMA.R_oeis_a092816_R1_H1_R1

open Finset Filter OMA.S_oeis_a092816

/-- A uniform finite comparison with an explicit charge for the small terms. -/
def H1 : Prop := ∀ (n : ℕ) (s : Finset ℕ), 1 ≤ n → (∀ p ∈ s, 1 ≤ p ∧ p < n) →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
    let W := ∑ p ∈ s, Real.log (p : ℝ) ^ 2
    let U := (s.card : ℝ) * Real.log (n : ℝ) ^ 2
    W ≤ U ∧ (1-δ)^2 * U ≤ W + (n : ℝ)^(1-δ) * Real.log (n : ℝ)^2

/-- Open weighted lower bound with all of the original integer precisions. -/
def H2 : Prop := ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 30 ≤ n →
    (k : ℝ) * (2 * twinPrimeConst * (n : ℝ)) ≤
      ((k : ℝ) + 1) * ∑ p ∈ (range n).filter (fun p => p.Prime ∧ (2*p+1).Prime),
        Real.log (p : ℝ)^2

/-- The cutoff loss is little-o of n, independently of the sets being counted. -/
theorem cutoff_error {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^(1-δ) * Real.log (n : ℝ)^2 ≤ ε * n := by
  have hc : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (isLittleO_log_rpow_rpow_atTop 2 hδ).comp_tendsto hc
  filter_upwards [h.def hε, hc.eventually (eventually_gt_atTop 0)] with n hn hn0
  change 0 < (n : ℝ) at hn0
  change ‖Real.log (n : ℝ) ^ (2 : ℝ)‖ ≤ ε * ‖(n : ℝ)^δ‖ at hn
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hn
  calc
    _ ≤ (n : ℝ)^(1-δ) * (ε * (n : ℝ)^δ) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = ε * n := by
      rw [mul_left_comm, ← Real.rpow_add hn0, sub_add_cancel, Real.rpow_one]

/-- Use precision 2k+1 before the cutoff. The remaining slack pays both
for shrinking the logarithm and for discarding the small terms. -/
theorem transfer {k C n U W : ℝ} (hk : 0 ≤ k) (hC : 0 < C) (hn : 0 ≤ n)
    (h : (2*k+1) * (C*n) ≤ (2*k+2)*U)
    (hw : (1-1/(8*(k+1)))^2 * U ≤ W + C/(4*(k+1))*n) :
    k * (C*n) ≤ (k+1) * W := by
  let δ := 1/(8*(k+1))
  have hd : 0 ≤ δ := by dsimp [δ]; positivity
  have hid : 8*(k+1)*δ = 1 := by
    dsimp [δ]
    field_simp
  have he : (k+1) * (C/(4*(k+1))*n) = C*n/4 := by
    field_simp
  have hcoef : k + 1/4 ≤ (1-δ)^2 * (k + 1/2) := by
    nlinarith [mul_nonneg (show 0 ≤ k + 1/2 by linarith) (sq_nonneg δ)]
  change (1-δ)^2 * U ≤ _ at hw
  have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg (1-δ))
  have h2 := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hC.le hn)
  have h3 := mul_le_mul_of_nonneg_left hw (show 0 ≤ k+1 by linarith)
  linarith only [h1, h2, h3, he]

/-- One threshold works simultaneously for every subset of positive
integers strictly below n. -/
theorem uniform_comparison (cut : H1) {δ ε : ℝ} (hd : 0 < δ)
    (hd' : δ ≤ 1) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s : Finset ℕ, (∀ p ∈ s, 1 ≤ p ∧ p < n) →
      (1-δ)^2 * ((s.card : ℝ) * Real.log (n : ℝ)^2) ≤
        (∑ p ∈ s, Real.log (p : ℝ)^2) + ε * n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (cutoff_error hd he)
  refine ⟨max N 1, fun n hn s hs => ?_⟩
  exact (cut n s (by omega) hs δ hd.le hd').2.trans
    (add_le_add_right (hN n (by omega)) _)

/-- Transfer both ways for an arbitrary family and any real leading constant. -/
theorem weighted_iff (cut : H1) (S : ℕ → Finset ℕ)
    (hs : ∀ n, ∀ p ∈ S n, 1 ≤ p ∧ p < n) (C : ℝ) :
    (∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 30 ≤ n →
      (k : ℝ) * (C * n) ≤ ((k : ℝ)+1) * ∑ p ∈ S n, Real.log (p : ℝ)^2) ↔
    (∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 30 ≤ n →
      (k : ℝ) * (C * n) ≤ ((k : ℝ)+1) * ((S n).card : ℝ) * Real.log (n : ℝ)^2) := by
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := h k
    refine ⟨N, fun n hn h30 => (hN n hn h30).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (cut n (S n) (by omega) (hs n) 0 le_rfl zero_le_one).1
      (by positivity)
  · intro h k
    by_cases hC : 0 < C
    · let δ := 1 / (8*((k : ℝ)+1))
      let ε := C / (4*((k : ℝ)+1))
      have hd : 0 < δ := by dsimp [δ]; positivity
      have hd' : δ ≤ 1 := by
        dsimp [δ]
        exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have he : 0 < ε := by dsimp [ε]; positivity
      obtain ⟨N, hN⟩ := uniform_comparison cut hd hd' he
      obtain ⟨M, hM⟩ := h (2*k+1)
      refine ⟨max N M, fun n hn h30 => ?_⟩
      apply transfer (Nat.cast_nonneg k) hC (Nat.cast_nonneg n)
        (U := ((S n).card : ℝ) * Real.log (n : ℝ)^2)
      · have hcount := hM n (by omega) h30
        push_cast at hcount
        linarith only [hcount]
      · exact hN n (by omega) (S n) (hs n)
    · refine ⟨0, fun n _ _ => le_trans ?_ (mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => sq_nonneg _))⟩
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hC) (by positivity))

theorem equivalent (cut : H1) : H2 ↔ OMA.R_oeis_a092816_R1.H1 := by
  let S := fun n => (range n).filter (fun p => p.Prime ∧ (2*p+1).Prime)
  have hs (n : ℕ) : ∀ p ∈ S n, 1 ≤ p ∧ p < n := by
    intro p hp
    obtain ⟨hlt, hpr, _⟩ := mem_filter.mp hp
    exact ⟨hpr.pos, mem_range.mp hlt⟩
  exact weighted_iff cut S hs (2 * twinPrimeConst)

theorem main : H1 → H2 → OMA.R_oeis_a092816_R1.H1 :=
  fun cut => (equivalent cut).mp

end OMA.R_oeis_a092816_R1_H1_R1
