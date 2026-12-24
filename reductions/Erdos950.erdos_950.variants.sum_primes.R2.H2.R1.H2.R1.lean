import OMAReductions.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1

-- Credit: @ihor-sokoliuk

/-!
A sliding-window criterion for the reciprocal prime energy. The parent
reductions/Erdos950.erdos_950.variants.sum_primes.R2.H2.R1.lean
specifies the prime-rank target. We use the rank reindexing lemma of
reductions/Erdos950.erdos_950.variants.sum_primes.R2.lean.

Related reductions/Erdos950.erdos_950.variants.sum_primes.R2.H2.R3.lean
uses pointwise cumulative gap estimates. Here the single open input
is an averaged window estimate with a rank-dependent cutoff.

For h ≥ 0 the window ends at t and spans h+1 integer steps.
A pair at distance d contributes to exactly (h+2-d)₊ windows. The second
difference of the reciprocal kernel converts these triangular counts to
reciprocal energy, up to a uniformly bounded error after truncation.
-/

namespace OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1_H2_R1

open Finset Erdos950
open scoped Nat.Prime

/-- Double count all pairs in integer windows, including both endpoints. -/
def H1 : Prop := ∀ (a : ℕ → ℕ), StrictMono a → ∀ M H : ℕ,
    (∑ t ∈ range (a M + H),
      ((range M).filter fun i => a i ≤ t ∧ t ≤ a i + H).card.choose 2) =
    ∑ i ∈ range M, ∑ j ∈ range i, (H + 1 - (a i - a j))

/-- The open weighted second factorial moment estimate for the first M primes. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    let a := Nat.nth Nat.Prime
    (k : ℝ) * (∑ h ∈ range (M ^ 2),
      (1 / ((h : ℝ) + 1) - 2 / ((h : ℝ) + 2) + 1 / ((h : ℝ) + 3)) *
      (∑ t ∈ range (a M + (h + 1)),
        (((range M).filter fun i => a i ≤ t ∧ t ≤ a i + (h + 1)).card.choose 2 : ℝ))) ≤
      ((k + 1 : ℕ) : ℝ) * M

/-- A twice telescoped reciprocal. The endpoint formula also applies at d = D+1. -/
theorem triangular_identity (d D : ℕ) (hd : 0 < d) :
    (∑ h ∈ range D,
      (1 / ((h : ℝ) + 1) - 2 / ((h : ℝ) + 2) + 1 / ((h : ℝ) + 3)) *
        ((h + 2 - d : ℕ) : ℝ)) =
      if d ≤ D + 1 then
        1 / (d : ℝ) - (1 / ((D : ℝ) + 1) +
          ((D : ℝ) + 1 - d) * (1 / ((D : ℝ) + 1) - 1 / ((D : ℝ) + 2)))
      else 0 := by
  induction D with
  | zero =>
    by_cases h : d ≤ 0 + 1
    · have : d = 1 := by omega
      subst d
      norm_num
    · simp only [range_zero, sum_empty, if_neg h]
  | succ D ih =>
    rw [sum_range_succ, ih]
    by_cases h : d ≤ D + 1
    · rw [if_pos h, if_pos (show d ≤ D.succ + 1 by omega),
        Nat.cast_sub (show d ≤ D + 2 by omega)]
      push_cast
      ring
    · rw [if_neg h, Nat.sub_eq_zero_of_le (show D + 2 ≤ d by omega)]
      by_cases h' : d ≤ D.succ + 1
      · rw [if_pos h', show d = D + 2 by omega]
        push_cast
        ring
      · simp [h']

theorem kernel_error (d D : ℕ) (hd : 0 < d) :
    let E := 1 / (d : ℝ) - (∑ h ∈ range D,
      (1 / ((h : ℝ) + 1) - 2 / ((h : ℝ) + 2) + 1 / ((h : ℝ) + 3)) *
        ((h + 2 - d : ℕ) : ℝ))
    0 ≤ E ∧ E ≤ 2 / ((D : ℝ) + 1) := by
  rw [triangular_identity d D hd]
  dsimp only
  split
  · rename_i h
    have hd' : (d : ℝ) ≤ D + 1 := by exact_mod_cast h
    have hdiff : 0 ≤ 1 / ((D : ℝ) + 1) - 1 / ((D : ℝ) + 2) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
    rw [sub_sub_cancel]
    constructor
    · exact add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hd') hdiff)
    · have hmul := mul_le_mul_of_nonneg_right
        (sub_le_self ((D : ℝ) + 1) (Nat.cast_nonneg d)) hdiff
      refine le_trans (add_le_add_right hmul _) ?_
      field_simp
      linarith
  · rename_i h
    have he : (D : ℝ) + 1 ≤ d := by exact_mod_cast le_of_not_ge h
    rw [sub_zero]
    exact ⟨by positivity, (one_div_le_one_div_of_le (by positivity) he).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))⟩

/-- The total endpoint error for the unordered pairs at the rank-squared cutoff. -/
theorem terminal_bound (M : ℕ) :
    (∑ i ∈ range M, ∑ _j ∈ range i, (2 : ℝ) / ((M : ℝ) ^ 2 + 1)) ≤ 1 := by
  have hm : (∑ i ∈ range M, (i : ℝ)) * 2 ≤ (M : ℝ) ^ 2 := by
    have hb : (∑ i ∈ range M, i) * 2 ≤ M ^ 2 := by
      rw [sum_range_id_mul_two, pow_two]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    rw [← Nat.cast_sum]
    exact_mod_cast hb
  simp only [sum_const, card_range, nsmul_eq_mul]
  rw [← sum_mul, ← mul_div_assoc]
  exact (div_le_one (by positivity)).mpr (hm.trans (by linarith))

/-- The sliding-window approximation underestimates the energy by at most one,
uniformly for every strictly increasing sequence and every prefix size. -/
theorem window_error (win : H1) {a : ℕ → ℕ} (ha : StrictMono a) (M : ℕ) :
    let W := (∑ h ∈ range (M ^ 2),
      (1 / ((h : ℝ) + 1) - 2 / ((h : ℝ) + 2) + 1 / ((h : ℝ) + 3)) *
      (∑ t ∈ range (a M + (h + 1)),
        (((range M).filter fun i => a i ≤ t ∧ t ≤ a i + (h + 1)).card.choose 2 : ℝ)))
    let E := ∑ i ∈ range M, ∑ j ∈ range i, 1 / ((a i - a j : ℕ) : ℝ)
    0 ≤ E - W ∧ E - W ≤ 1 := by
  have hw (h : ℕ) :
      (∑ t ∈ range (a M + (h + 1)),
        (((range M).filter fun i => a i ≤ t ∧ t ≤ a i + (h + 1)).card.choose 2 : ℝ)) =
      ∑ i ∈ range M, ∑ j ∈ range i, ((h + 2 - (a i - a j) : ℕ) : ℝ) := by
    simpa only [Nat.cast_sum] using congrArg (fun n : ℕ => (n : ℝ)) (win a ha M (h + 1))
  have reindex :
      (∑ h ∈ range (M ^ 2),
      (1 / ((h : ℝ) + 1) - 2 / ((h : ℝ) + 2) + 1 / ((h : ℝ) + 3)) *
      (∑ t ∈ range (a M + (h + 1)),
        (((range M).filter fun i => a i ≤ t ∧ t ≤ a i + (h + 1)).card.choose 2 : ℝ))) =
        ∑ i ∈ range M, ∑ j ∈ range i,
          ∑ h ∈ range (M ^ 2), (1 / ((h : ℝ) + 1) - 2 / ((h : ℝ) + 2) + 1 / ((h : ℝ) + 3)) *
            ((h + 2 - (a i - a j) : ℕ) : ℝ) := by
    simp_rw [hw, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  dsimp only
  rw [reindex]
  simp_rw [← sum_sub_distrib]
  constructor
  · refine sum_nonneg fun i _ => sum_nonneg fun j hj => ?_
    exact (kernel_error (a i - a j) (M ^ 2) (Nat.sub_pos_of_lt (ha (mem_range.mp hj)))).1
  · refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j hj => ?_) (terminal_bound M)
    rw [← Nat.cast_pow]
    exact (kernel_error (a i - a j) (M ^ 2) (Nat.sub_pos_of_lt (ha (mem_range.mp hj)))).2

theorem prime_energy (M : ℕ) :
    let a := Nat.nth Nat.Prime
    (∑ i ∈ range M, f (a i)) =
      ∑ i ∈ range M, ∑ j ∈ range i, 1 / ((a i - a j : ℕ) : ℝ) := by
  intro a
  have ha : StrictMono a := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine sum_congr rfl fun i _ => ?_
  rw [show f (a i) = ∑ q ∈ (a i).primesBelow, 1 / ((a i : ℝ) - q)
      by simp only [f, Nat.primesBelow, Nat.prime_iff],
    OMA.R_Erdos950_erdos_950_variants_sum_primes_R2.sum_primes_by_rank,
    Nat.primeCounting'_nth_eq]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.cast_sub (ha (mem_range.mp hj)).le]

/-- The rank estimate is equivalent to the window inequality. Doubling the
precision pays for the error as soon as M ≥ 2k. -/
theorem equivalent (win : H1) : H2 ↔ OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1.H2 := by
  let a := Nat.nth Nat.Prime
  have ha : StrictMono a := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  constructor
  · intro h k hk
    obtain ⟨m, hm⟩ := h (2 * k) (by omega)
    refine ⟨max m (2 * k), fun M hM => ?_⟩
    have hu := hm M (le_of_max_le_left hM)
    have hlarge : 2 * (k : ℝ) ≤ M := by exact_mod_cast le_of_max_le_right hM
    have he := (window_error win ha M).2
    rw [prime_energy]
    dsimp only [a] at hu he ⊢
    push_cast at hu ⊢
    linarith only [hu, hlarge, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · intro h k hk
    obtain ⟨m, hm⟩ := h k hk
    refine ⟨m, fun M hM => ?_⟩
    have hu := hm M hM
    rw [prime_energy] at hu
    exact (mul_le_mul_of_nonneg_left
      (sub_nonneg.mp (window_error win ha M).1) (Nat.cast_nonneg k)).trans hu

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1.H2 :=
  fun win => (equivalent win).mp

end OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1_H2_R1
