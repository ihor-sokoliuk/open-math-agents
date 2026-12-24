import OMAReductions.R_oeis_a394263_R1_H2_R1

/-!
# A modular sieve and a previous-prefix collision test for A394263

We use the source indexing beginning with the leading 3. The prefix
integer modulo 9 detects the digit sum modulo 9. The parity of the sum
also distinguishes 0 and 9. Once both tests pass, equality at the
minimum collision count one step earlier forces exact balance.

The parent reduction already observes that zero squared distance
forces uniform counts. Here we also need the converse.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_oeis_a394263_R1_H2_R1_H2_R2

open Finset OMA.S_oeis_a394263

/-- The arithmetic remainder only tests lengths passing both modular
checks. The collision count uses the prefix before the last digit. -/
def H1 : Prop :=
  ∀ j t : ℕ, 20 < j+1 → j+1 = 10*t →
    9 ∣ (⌊Real.pi * 10^j⌋).toNat →
    (∑ i ∈ range (j+1), piDigit i) % 2 = t % 2 →
    j^2 + 9 < 10 * ∑ d ∈ range 10, (freq j d)^2

/-- Collision bound for every earlier prefix of a balanced string.
The excess above the uniform baseline is at most nine times the
squared length of the remaining suffix. -/
def H2 : Prop :=
  ∀ j k t : ℕ, j ≤ k → k = 10*t →
    (∀ d ∈ range 10, freq k d = t) →
    10 * (∑ d ∈ range 10, (freq j d)^2) ≤ j^2 + 9*(k-j)^2

theorem digit_lt (j : ℕ) : piDigit j < 10 := Nat.mod_lt _ (by decide)

theorem freq_step (j d : ℕ) :
    freq (j+1) d = freq j d + if piDigit j = d then 1 else 0 := by
  unfold freq
  rw [range_add_one, filter_insert]
  split <;> simp

/-- Each digit contributes its own weight once. -/
theorem weights (j : ℕ) (w : ℕ → ℕ) :
    ∑ i ∈ range j, w (piDigit i) = ∑ d ∈ range 10, w d * freq j d := by
  induction j with
  | zero => simp [freq]
  | succ j ih =>
    rw [sum_range_succ, ih]
    simp only [freq_step, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero]
    simp [digit_lt]

theorem count_digits (j : ℕ) : ∑ d ∈ range 10, freq j d = j := by
  simpa using (weights j (fun _ => 1)).symm

/-- The floor convention gives a base-ten recurrence with no assumption
about the existence of a unique infinite decimal representation. -/
theorem prefix_step (j : ℕ) :
    (⌊Real.pi * 10^(j+1)⌋).toNat =
      10 * (⌊Real.pi * 10^j⌋).toNat + piDigit (j+1) := by
  let x := Real.pi * 10^j
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ 10*x := by positivity
  have hx' : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
  have hy' : 0 ≤ ⌊10*x⌋ := Int.floor_nonneg.mpr hy
  have hlo : 10 * ⌊x⌋ ≤ ⌊10*x⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith [Int.floor_le x]
  have hhi : ⌊10*x⌋ < 10 * ⌊x⌋ + 10 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith [Int.lt_floor_add_one x]
  unfold piDigit
  rw [show Real.pi * 10^(j+1) = 10*x by unfold x; ring]
  change ⌊10*x⌋.toNat = 10 * ⌊x⌋.toNat + ⌊10*x⌋.toNat % 10
  omega

theorem prefix_residue (j : ℕ) :
    (⌊Real.pi * 10^j⌋).toNat % 9 = (∑ i ∈ range (j+1), piDigit i) % 9 := by
  induction j with
  | zero =>
    have hf : ⌊Real.pi⌋ = 3 := Int.floor_eq_iff.mpr
      ⟨by norm_num; exact Real.pi_gt_three.le, by norm_num; exact Real.pi_lt_four⟩
    norm_num [piDigit, hf]
    decide
  | succ j ih =>
    rw [prefix_step, sum_range_succ]
    omega

theorem balanced_iff {k t : ℕ} (hk : 0 < k) (ht : k = 10*t) :
    dist2 k = 0 ↔ ∀ d ∈ range 10, freq k d = t := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [dist2, sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h d hd
    have hh := sub_eq_zero.mp (sq_eq_zero_iff.mp (h d hd))
    rw [div_eq_div_iff hk' (by norm_num), one_mul] at hh
    have hh' : freq k d * 10 = k := by exact_mod_cast hh
    omega
  · intro h d hd
    rw [h d hd, sub_eq_zero.mpr ((div_eq_div_iff hk' (by norm_num)).mpr
      (by rw [ht]; push_cast; ring))]
    norm_num

/-- The signed deficits have an explicit second moment. -/
theorem deficit_square (j t : ℕ) :
    (∑ d ∈ range 10, ((t : ℤ) - freq j d)^2) =
    10*(t : ℤ)^2 - 2*t*j + ((∑ d ∈ range 10, (freq j d)^2 : ℕ) : ℤ) := by
  have hsum : ∑ d ∈ range 10, (freq j d : ℤ) = j := by exact_mod_cast count_digits j
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum, sum_const,
    nsmul_eq_mul, card_range]
  push_cast
  ring

/-- A single earlier digit table can exclude a whole interval of
candidate return times, including the far endpoint. -/
theorem exclude_interval (h2 : H2) (j b : ℕ)
    (he : j^2 + 9*b^2 < 10 * ∑ d ∈ range 10, (freq j d)^2) :
    ∀ k : ℕ, 0 < k → 10 ∣ k → j ≤ k → k ≤ j+b → dist2 k ≠ 0 := by
  rintro k hk ⟨t, ht⟩ hj hb hz
  have h := h2 j k t hj ht ((balanced_iff hk ht).mp hz)
  have hp := Nat.pow_le_pow_left (show k-j ≤ b by omega) 2
  omega

/-- At length 10t−1 the smallest possible collision count forces
exactly one missing copy of exactly one digit. -/
theorem unique_deficit (j t : ℕ) (hj : j+1 = 10*t)
    (he : 10 * (∑ d ∈ range 10, (freq j d)^2) ≤ j^2 + 9) :
    ∃ r ∈ range 10, ∀ d ∈ range 10,
      freq j d + (if r = d then 1 else 0) = t := by
  let D (d : ℕ) := (t : ℤ) - freq j d
  have hsum : (∑ d ∈ range 10, D d) = 1 := by
    have hs : ∑ d ∈ range 10, (freq j d : ℤ) = j := by exact_mod_cast count_digits j
    unfold D
    rw [sum_sub_distrib, hs, sum_const, card_range, nsmul_eq_mul]
    omega
  have he' : 10 * ((∑ d ∈ range 10, (freq j d)^2 : ℕ) : ℤ) ≤ (j : ℤ)^2 + 9 := by
    exact_mod_cast he
  have hsq : (∑ d ∈ range 10, (D d)^2) ≤ 1 := by
    unfold D
    rw [deficit_square]
    have hj' : (j : ℤ) = 10*t-1 := by omega
    rw [show 2*(t:ℤ)*j = 2*t*(10*t-1) by rw [hj']]
    rw [show (j:ℤ)^2 = (10*t-1)^2 by rw [hj']] at he'
    linarith
  obtain ⟨r, hr, hr0⟩ : ∃ r ∈ range 10, D r ≠ 0 := by
    by_contra! hall
    rw [sum_eq_zero hall] at hsum
    omega
  have hpos : 0 < (D r)^2 := sq_pos_of_ne_zero hr0
  rw [← add_sum_erase _ _ hr] at hsq
  have hzero : ∀ d ∈ (range 10).erase r, (D d)^2 = 0 := by
    have hn : 0 ≤ ∑ d ∈ (range 10).erase r, (D d)^2 :=
      sum_nonneg (fun _ _ => sq_nonneg _)
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp (by omega)
  have hz : ∀ d ∈ (range 10).erase r, D d = 0 :=
    fun d h => sq_eq_zero_iff.mp (hzero d h)
  rw [← add_sum_erase _ _ hr, sum_eq_zero hz, add_zero] at hsum
  refine ⟨r, hr, ?_⟩
  intro d hd
  by_cases h : r = d
  · subst d
    rw [if_pos rfl]
    unfold D at hsum
    omega
  · rw [if_neg h]
    have hh := hz d (mem_erase.mpr ⟨Ne.symm h, hd⟩)
    unfold D at hh
    omega

theorem digit_sum_uniform (k t : ℕ) (h : ∀ d ∈ range 10, freq k d = t) :
    (∑ i ∈ range k, piDigit i) = 45*t := by
  rw [weights k (fun d => d)]
  calc
    _ = ∑ d ∈ range 10, d*t := sum_congr rfl fun d hd => by rw [h d hd]
    _ = 45*t := by rw [← sum_mul, show ∑ d ∈ range 10, d = 45 by decide]

/-- The last digit closes the unique deficit if both modular tests pass. -/
theorem test_sufficient (j t : ℕ) (hj : j+1 = 10*t)
    (h9 : 9 ∣ (⌊Real.pi * 10^j⌋).toNat)
    (h2 : (∑ i ∈ range (j+1), piDigit i) % 2 = t % 2)
    (he : 10 * (∑ d ∈ range 10, (freq j d)^2) ≤ j^2 + 9) : dist2 (j+1) = 0 := by
  obtain ⟨r, hr, h⟩ := unique_deficit j t hj he
  have hd : (∑ i ∈ range j, piDigit i) + r = 45*t := by
    calc
      _ = ∑ d ∈ range 10, d * (freq j d + if r = d then 1 else 0) := by
        rw [weights j (fun d => d)]
        simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero]
        simp [hr]
      _ = ∑ d ∈ range 10, d*t := sum_congr rfl fun d hh => by rw [h d hh]
      _ = 45*t := by rw [← sum_mul, show ∑ d ∈ range 10, d = 45 by decide]
  rw [Nat.dvd_iff_mod_eq_zero, prefix_residue, sum_range_succ] at h9
  rw [sum_range_succ] at h2
  have hlast : piDigit j = r := by
    have hlt := digit_lt j
    have hrl := mem_range.mp hr
    omega
  apply (balanced_iff (by omega) hj).mpr
  intro d hm
  rw [freq_step, hlast]
  exact h d hm

theorem initial_sieve : ¬ 9 ∣ (⌊Real.pi * 10^9⌋).toNat ∧
    ¬ 9 ∣ (⌊Real.pi * 10^19⌋).toNat := by
  have h₁ : ⌊Real.pi * 10^9⌋ = 3141592653 := by
    apply Int.floor_eq_iff.mpr
    norm_num
    constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
  have h₂ : ⌊Real.pi * 10^19⌋ = 31415926535897932384 := by
    apply Int.floor_eq_iff.mpr
    norm_num
    constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
  rw [h₁, h₂]
  decide

theorem criterion_necessary (h : OMA.R_oeis_a394263_R1_H2_R1.H2) : H1 := by
  intro j t _ hj h9 h2
  by_contra! he
  exact h (j+1) (by omega) ⟨t, hj⟩ (test_sufficient j t hj h9 h2 he)

theorem main : H1 → H2 → OMA.R_oeis_a394263_R1_H2_R1.H2 := by
  rintro h1 h2 (_ | j) hk ⟨t, ht⟩ hz
  · omega
  have hu := (balanced_iff hk ht).mp hz
  have hs := digit_sum_uniform (j+1) t hu
  have h9 : 9 ∣ (⌊Real.pi * 10^j⌋).toNat := by
    rw [Nat.dvd_iff_mod_eq_zero, prefix_residue, hs]
    omega
  have hlarge : 20 < j+1 := by
    by_contra! hn
    rcases (show j = 9 ∨ j = 19 by omega) with rfl | rfl
    · exact initial_sieve.1 h9
    · exact initial_sieve.2 h9
  have hp : (∑ i ∈ range (j+1), piDigit i) % 2 = t % 2 := by omega
  have hbound := h2 j (j+1) t (by omega) ht hu
  rw [Nat.add_sub_cancel_left, one_pow, mul_one] at hbound
  exact (h1 j t hlarge ht h9 hp).not_ge hbound

end OMA.R_oeis_a394263_R1_H2_R1_H2_R2


