import OMAReductions.R_wp_supersingular_primes_R1

namespace OMA.R_wp_supersingular_primes_R1_H2_R1

open OMA.S_wp_supersingular_primes Filter Finset
open scoped Classical

/-- Lower bound for the triangularly smoothed logarithmic sum, sampled
only at powers of two. -/
def H1 : Prop :=
  ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → jInv A B ∉ cmJ →
    (∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 4 ∣ A ∧ (q : ℤ) ^ 6 ∣ B)) →
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ k : ℕ in atTop,
      let X : ℕ := 2^k
      a * X * Real.sqrt X ≤
        ∑ p ∈ (range (X+1)).filter (IsSupersingular A B), ((X : ℝ)-p) * Real.log p

/-- Upper bound for the same dyadic sums. The constants and thresholds
can depend on the model and need not be shared with H1. -/
def H2 : Prop :=
  ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → jInv A B ∉ cmJ →
    (∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 4 ∣ A ∧ (q : ℤ) ^ 6 ∣ B)) →
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ k : ℕ in atTop,
      let X : ℕ := 2^k
      (∑ p ∈ (range (X+1)).filter (IsSupersingular A B), ((X : ℝ)-p) * Real.log p) ≤
        b * X * Real.sqrt X

/-- Finite removal of the logarithmic weight with a lower order remainder.
There is no distributional or primality assumption on the set. -/
def H3 : Prop :=
  ∀ (s : Finset ℕ) (N : ℕ), 1 ≤ N →
    (s.card : ℝ) * Real.log N ≤
      16 * Real.sqrt (Real.sqrt N) + 8 * ∑ p ∈ s, Real.log p

theorem log_nat_nonneg (p : ℕ) : 0 ≤ Real.log (p : ℝ) := by
  rcases p.eq_zero_or_pos with h | h
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ p from h))

section

variable (P : ℕ → Prop) [DecidablePred P]

theorem count_eq (N : ℕ) :
    Nat.card {p : ℕ // (p : ℝ) ≤ N ∧ P p} = ((range (N+1)).filter P).card := by
  let s := (range (N+1)).filter P
  have he : {p : ℕ | (p : ℝ) ≤ N ∧ P p} = (s : Set ℕ) := by
    ext p
    simp [s]
  change Nat.card {p : ℕ | (p : ℝ) ≤ N ∧ P p} = _
  rw [he, Nat.card_eq_fintype_card]
  exact Fintype.card_coe _

theorem tent_le_count {X N : ℕ} (h : X ≤ N) :
    (∑ p ∈ (range (X+1)).filter P, ((X : ℝ)-p) * Real.log p) ≤
      X * (((range (N+1)).filter P).card * Real.log N : ℝ) := by
  have hs : (range (X+1)).filter P ⊆ (range (N+1)).filter P :=
    filter_subset_filter _ (range_mono (by omega))
  calc
    _ ≤ ∑ _p ∈ (range (X+1)).filter P, (X : ℝ) * Real.log N := by
      apply sum_le_sum
      intro p hp
      have hpX := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
      have hl : Real.log (p : ℝ) ≤ Real.log N := by
        rcases p.eq_zero_or_pos with h0 | h0
        · simpa [h0] using log_nat_nonneg N
        exact Real.log_le_log (by positivity) (by exact_mod_cast hpX.trans h)
      exact mul_le_mul (sub_le_self _ (by positivity)) hl (log_nat_nonneg p) (by positivity)
    _ ≤ ∑ _p ∈ (range (N+1)).filter P, (X : ℝ) * Real.log N :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => mul_nonneg (by positivity) (log_nat_nonneg N)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem mass_le_tent {N X : ℕ} (h : 2*N ≤ X) :
    (N : ℝ) * (∑ p ∈ (range (N+1)).filter P, Real.log p) ≤
      ∑ p ∈ (range (X+1)).filter P, ((X : ℝ)-p) * Real.log p := by
  rw [mul_sum]
  have hs : (range (N+1)).filter P ⊆ (range (X+1)).filter P :=
    filter_subset_filter _ (range_mono (by omega))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · apply sum_le_sum
    intro p hp
    have hpN := mem_range.mp (mem_filter.mp hp).1
    exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr
      (by exact_mod_cast (show N+p ≤ X by omega))) (log_nat_nonneg p)
  · intro p hp _
    have hpX := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hpX)) (log_nat_nonneg p)

theorem sqrt_comparison {X Y : ℕ} (h : X ≤ 4*Y) :
    Real.sqrt X ≤ 2 * Real.sqrt Y := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  norm_num
  exact_mod_cast h

theorem unsmooth (hw : H3) {N X Y : ℕ} (hN : 1 < N)
    (hX : 0 < X) (hXN : X ≤ N) (hNX : N ≤ 4*X)
    (hNY : 2*N ≤ Y) (hYN : Y ≤ 4*N)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : a * X * Real.sqrt X ≤
      ∑ p ∈ (range (X+1)).filter P, ((X : ℝ)-p) * Real.log p)
    (hu : (∑ p ∈ (range (Y+1)).filter P, ((Y : ℝ)-p) * Real.log p) ≤
      b * Y * Real.sqrt Y) :
    a/2 * Real.sqrt N / Real.log N ≤ ((range (N+1)).filter P).card ∧
    (((range (N+1)).filter P).card : ℝ) ≤ (16+64*b) * Real.sqrt N / Real.log N := by
  have hlog := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast hN)
  constructor
  · apply (div_le_iff₀ hlog).mpr
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < X by positivity)
    calc
      _ ≤ (X : ℝ) * (a/2 * (2 * Real.sqrt X)) := by
        gcongr
        exact sqrt_comparison hNX
      _ = a * X * Real.sqrt X := by ring
      _ ≤ _ := hl.trans (tent_le_count P hXN)
  · apply (le_div_iff₀ hlog).mpr
    have hmass : (∑ p ∈ (range (N+1)).filter P, Real.log p) ≤
        8*b * Real.sqrt N := by
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < N by positivity)
      calc
        _ ≤ b * Y * Real.sqrt Y := (mass_le_tent P hNY).trans hu
        _ ≤ b * (4 * N) * (2 * Real.sqrt N) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hYN) hb.le)
            (sqrt_comparison hYN) (by positivity) (by positivity)
        _ = _ := by ring
    have hsmall : Real.sqrt (Real.sqrt N) ≤ Real.sqrt N :=
      Real.sqrt_le_self_iff.mpr (Or.inr (Real.one_le_sqrt.mpr
        (by exact_mod_cast hN.le)))
    exact (hw _ N hN.le).trans (by linarith only [hsmall, hmass])

/-- Transfer from two independent eventual dyadic estimates to the full
counting range. The lower sample is at most N and the upper sample is
between 2N and 4N, so there is no boundary loss in the upper estimate. -/
theorem dyadic_transfer (hw : H3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : ∀ᶠ k : ℕ in atTop,
      let X : ℕ := 2^k
      a * X * Real.sqrt X ≤
        ∑ p ∈ (range (X+1)).filter P, ((X : ℝ)-p) * Real.log p)
    (hu : ∀ᶠ k : ℕ in atTop,
      let X : ℕ := 2^k
      (∑ p ∈ (range (X+1)).filter P, ((X : ℝ)-p) * Real.log p) ≤
        b * X * Real.sqrt X) :
    ∀ᶠ N : ℕ in atTop,
      a/2 * Real.sqrt N / Real.log N ≤ Nat.card {p : ℕ // (p : ℝ) ≤ N ∧ P p} ∧
      (Nat.card {p : ℕ // (p : ℝ) ≤ N ∧ P p} : ℝ) ≤
        (16+64*b) * Real.sqrt N / Real.log N := by
  obtain ⟨k₀, h₀⟩ := eventually_atTop.mp (hl.and hu)
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop (2^k₀)] with N hN hbase
  let k := Nat.log 2 N
  have hk : k₀ ≤ k := (Nat.le_log_iff_pow_le (by decide) (by omega : N ≠ 0)).mpr hbase
  have h1 : 2^k ≤ N := Nat.pow_log_le_self 2 (by omega)
  have h2 : N < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  rw [pow_succ] at h2
  rw [count_eq P]
  exact unsmooth P hw hN (by positivity : 0 < 2^k) h1 (by omega)
    (by rw [pow_succ, pow_succ]; omega : 2*N ≤ 2^(k+2))
    (by rw [pow_succ, pow_succ]; omega) ha hb (h₀ k hk).1 (h₀ (k+2) (by omega)).2

/-- Conversely, the unweighted estimates imply the two smoothed bounds,
so restricting the analysis to dyadic cutoffs costs only constants. -/
theorem reverse_transfer (hw : H3) {a b : ℝ} (ha : 0 < a)
    (h : ∀ᶠ N : ℕ in atTop,
      a * Real.sqrt N / Real.log N ≤ Nat.card {p : ℕ // (p : ℝ) ≤ N ∧ P p} ∧
      (Nat.card {p : ℕ // (p : ℝ) ≤ N ∧ P p} : ℝ) ≤ b * Real.sqrt N / Real.log N) :
    ∀ᶠ k : ℕ in atTop,
      let X : ℕ := 2^k
      a/64 * X * Real.sqrt X ≤
        (∑ p ∈ (range (X+1)).filter P, ((X : ℝ)-p) * Real.log p) ∧
      (∑ p ∈ (range (X+1)).filter P, ((X : ℝ)-p) * Real.log p) ≤
        b * X * Real.sqrt X := by
  have ht : Tendsto (fun N : ℕ => Real.sqrt (Real.sqrt N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (h.and ((eventually_gt_atTop 1).and
    (ht.eventually (eventually_ge_atTop (32/a)))))
  filter_upwards [eventually_ge_atTop (M+1)] with k hk
  obtain _ | k := k
  · omega
  let N : ℕ := 2^k
  have hN : M ≤ N := (show M ≤ k by omega).trans (Nat.lt_two_pow_self (n := k)).le
  obtain ⟨⟨hl, _⟩, hN1, hbig⟩ := hM N hN
  obtain ⟨⟨_, hu⟩, hX1, _⟩ := hM (2*N) (by omega)
  rw [count_eq P, div_le_iff₀ (Real.log_pos (by exact_mod_cast hN1 : (1:ℝ) < N))] at hl
  rw [count_eq P, le_div_iff₀ (Real.log_pos (by exact_mod_cast hX1 : (1:ℝ) < (2*N:ℕ)))] at hu
  have hloss : 32 * Real.sqrt (Real.sqrt N) ≤ a * Real.sqrt N := by
    have he := mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mp hbig)
      (Real.sqrt_nonneg (Real.sqrt N))
    change Real.sqrt (Real.sqrt N) * 32 ≤
      Real.sqrt (Real.sqrt N) * (Real.sqrt (Real.sqrt N) * a) at he
    rw [← mul_assoc, Real.mul_self_sqrt (by positivity)] at he
    simpa only [mul_comm] using he
  have hmass : a/16 * Real.sqrt N ≤ ∑ p ∈ (range (N+1)).filter P, Real.log p := by
    linarith only [hl, hw ((range (N+1)).filter P) N hN1.le, hloss]
  rw [pow_succ', show 2^k = N from rfl]
  constructor
  · apply le_trans _ (mass_le_tent P (le_refl (2*N)))
    calc
      _ ≤ a/64 * ((2*N : ℕ) : ℝ) * (2 * Real.sqrt N) := by
        apply mul_le_mul_of_nonneg_left (sqrt_comparison (by omega)) (by positivity)
      _ = (N : ℝ) * (a/16 * Real.sqrt N) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
  · apply (tent_le_count P (le_refl (2*N))).trans
    exact (mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ (2*N : ℕ))).trans_eq
      (by ring)

end

theorem main : H1 → H2 → H3 → OMA.R_wp_supersingular_primes_R1.H2 := by
  intro h1 h2 hw A B hA hB hD hj hp
  obtain ⟨a, ha, hl⟩ := h1 A B hA hB hD hj hp
  obtain ⟨b, hb, hu⟩ := h2 A B hA hB hD hj hp
  exact ⟨a/2, 16+64*b, by positivity, dyadic_transfer (IsSupersingular A B) hw ha hb hl hu⟩

end OMA.R_wp_supersingular_primes_R1_H2_R1
