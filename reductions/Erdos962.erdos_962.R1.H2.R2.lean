import OMAReductions.R_Erdos962_erdos_962_R1
import Mathlib

/-!
# Erdős 962 via a bounded depth Bonferroni test

For an arbitrary finite prime family the binomial moments of hit multiplicities
are sums of floor differences. The odd truncation error is a single binomial
coefficient at every covered point. The depth required for equality is bounded
using the product of the distinct primes hitting a point. The strict estimate H1
is left open. With the elementary H2 it is equivalent to the parent bound.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_Erdos962_erdos_962_R1_H2_R2

open Finset Filter

/-- A strict upper bound at some odd truncation, with an explicit depth cap. -/
def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ᶠ n : ℕ in atTop, ∀ r m : ℕ, 0 < r → r ≤ m → m ≤ n →
    Real.rpow (Real.log (n : ℝ)) ((1 : ℝ) / 2 + (1 : ℝ) / (d : ℝ)) < Real.log (r : ℝ) →
    let P := (Ioc r (m + r)).filter Nat.Prime
    ∃ t : ℕ, 2 * t ≤ Nat.log (r + 1) (m + r) ∧
      (∑ k ∈ range (2 * t + 1), (-1 : ℤ) ^ k *
        (∑ S ∈ P.powersetCard (k + 1),
          (((m + r) / (∏ p ∈ S, p) - m / (∏ p ∈ S, p) : ℕ) : ℤ))) < (r : ℤ)

/-- Each factorial moment, divided by its factorial, counts prime intersections. -/
def H2 : Prop :=
  ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) → ∀ m r k : ℕ,
    (∑ S ∈ P.powersetCard k, (((m + r) / (∏ p ∈ S, p) - m / (∏ p ∈ S, p) : ℕ) : ℤ)) =
    ∑ x ∈ Ioc m (m + r), (Nat.choose (P.filter (fun p => p ∣ x)).card k : ℤ)

/-- Pascal's identity telescopes the local alternating sum. -/
theorem local_sum (s L : ℕ) :
    (∑ k ∈ range L, (-1 : ℤ) ^ k * (Nat.choose (s + 1) (k + 1) : ℤ)) =
    1 - (-1 : ℤ) ^ L * (Nat.choose s L : ℤ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, pow_succ, Nat.cast_add]
    ring

theorem odd_sum (c t : ℕ) :
    (∑ k ∈ range (2 * t + 1), (-1 : ℤ) ^ k * (Nat.choose c (k + 1) : ℤ)) =
    if 0 < c then 1 + (Nat.choose (c - 1) (2 * t + 1) : ℤ) else 0 := by
  cases c with
  | zero => simp
  | succ s =>
    rw [local_sum, if_pos (Nat.succ_pos _), Nat.succ_sub_one, pow_succ, pow_mul]
    norm_num

/-- The exact Bonferroni surplus, valid for any prime family and interval. -/
theorem bonferroni (moments : H2) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (m r t : ℕ) :
    let c := fun x : ℕ => (P.filter (fun p => p ∣ x)).card
    let hits := (Ioc m (m + r)).filter (fun x => 0 < c x)
    (∑ k ∈ range (2 * t + 1), (-1 : ℤ) ^ k *
        (∑ S ∈ P.powersetCard (k + 1),
          (((m + r) / (∏ p ∈ S, p) - m / (∏ p ∈ S, p) : ℕ) : ℤ))) =
      (hits.card : ℤ) + ∑ x ∈ hits, (Nat.choose (c x - 1) (2 * t + 1) : ℤ) := by
  let c := fun x : ℕ => (P.filter (fun p => p ∣ x)).card
  let hits := (Ioc m (m + r)).filter (fun x => 0 < c x)
  calc
    _ = ∑ k ∈ range (2 * t + 1), ∑ x ∈ Ioc m (m + r),
        (-1 : ℤ) ^ k * (Nat.choose (c x) (k + 1) : ℤ) := by
      apply sum_congr rfl
      intro k _
      rw [moments P hP m r (k + 1), mul_sum]
    _ = ∑ x ∈ hits, (1 + (Nat.choose (c x - 1) (2 * t + 1) : ℤ)) := by
      rw [sum_comm, sum_filter]
      exact sum_congr rfl fun x _ => odd_sum (c x) t
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_one]

/-- The product of the hits at x is at least (r+1) to their number. -/
theorem hit_bound {r m x : ℕ} (hr : 0 < r) (hx : x ∈ Ioc m (m + r)) :
    (((Ioc r (m + r)).filter Nat.Prime).filter (fun p => p ∣ x)).card ≤
      Nat.log (r + 1) (m + r) := by
  let D := ((Ioc r (m + r)).filter Nat.Prime).filter (fun p => p ∣ x)
  have hd : (∏ p ∈ D, p) ∣ x := prod_primes_dvd x
    (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2.prime)
    (fun p hp => (mem_filter.mp hp).2)
  apply Nat.le_log_of_pow_le (by omega)
  calc
    _ = ∏ _p ∈ D, (r + 1) := by rw [prod_const]
    _ ≤ ∏ p ∈ D, p := prod_le_prod' fun p hp =>
      (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    _ ≤ x := Nat.le_of_dvd (by have := (mem_Ioc.mp hx).1; omega) hd
    _ ≤ m + r := (mem_Ioc.mp hx).2

/-- Odd Bonferroni bounds become exact once the depth reaches the logarithm. -/
theorem depth_bounds (moments : H2) (m r t : ℕ) (hr : 0 < r) :
    let P := (Ioc r (m + r)).filter Nat.Prime
    let c := fun x : ℕ => (P.filter (fun p => p ∣ x)).card
    let hits := (Ioc m (m + r)).filter (fun x => 0 < c x)
    let B := (∑ k ∈ range (2 * t + 1), (-1 : ℤ) ^ k *
        (∑ S ∈ P.powersetCard (k + 1),
          (((m + r) / (∏ p ∈ S, p) - m / (∏ p ∈ S, p) : ℕ) : ℤ)))
    (hits.card : ℤ) ≤ B ∧ (Nat.log (r + 1) (m + r) ≤ 2 * t + 1 → B = (hits.card : ℤ)) := by
  let P := (Ioc r (m + r)).filter Nat.Prime
  let c := fun x : ℕ => (P.filter (fun p => p ∣ x)).card
  let hits := (Ioc m (m + r)).filter (fun x => 0 < c x)
  have hP (p : ℕ) (hp : p ∈ P) := (mem_filter.mp hp).2
  have eq : (∑ k ∈ range (2 * t + 1), (-1 : ℤ) ^ k *
        (∑ S ∈ P.powersetCard (k + 1),
          (((m + r) / (∏ p ∈ S, p) - m / (∏ p ∈ S, p) : ℕ) : ℤ))) =
      (hits.card : ℤ) + ∑ x ∈ hits, (Nat.choose (c x - 1) (2 * t + 1) : ℤ) :=
    bonferroni moments P hP m r t
  constructor
  · refine le_trans ?_ eq.ge
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
  · intro hdepth
    refine eq.trans ?_
    have hz : (∑ x ∈ hits, (Nat.choose (c x - 1) (2 * t + 1) : ℤ)) = 0 := by
      apply sum_eq_zero
      intro x hx
      have hc : c x ≤ Nat.log (r + 1) (m + r) := hit_bound hr (mem_filter.mp hx).1
      rw [Nat.choose_eq_zero_of_lt (by omega : c x - 1 < 2 * t + 1), Nat.cast_zero]
    rw [hz, add_zero]

/-- A strict truncation is equivalent to failure of full coverage.
The converse uses the largest odd depth permitted in H1. -/
theorem strict_iff (moments : H2) (m r : ℕ) (hr : 0 < r) :
    let P := (Ioc r (m + r)).filter Nat.Prime
    (∃ t : ℕ, 2 * t ≤ Nat.log (r + 1) (m + r) ∧
      (∑ k ∈ range (2 * t + 1), (-1 : ℤ) ^ k *
        (∑ S ∈ P.powersetCard (k + 1),
          (((m + r) / (∏ p ∈ S, p) - m / (∏ p ∈ S, p) : ℕ) : ℤ))) < (r : ℤ)) ↔
    ¬ (∀ i ∈ Set.Icc 1 r, ∃ p : ℕ, Nat.Prime p ∧ r < p ∧ p ∣ m + i) := by
  let P := (Ioc r (m + r)).filter Nat.Prime
  let c := fun x : ℕ => (P.filter (fun p => p ∣ x)).card
  let hits := (Ioc m (m + r)).filter (fun x => 0 < c x)
  have hP (p : ℕ) (hp : p ∈ P) := (mem_filter.mp hp).2
  have hsize : (Ioc m (m + r)).card = r := by rw [Nat.card_Ioc]; omega
  have full : hits.card = r ↔
      ∀ i ∈ Set.Icc 1 r, ∃ p : ℕ, Nat.Prime p ∧ r < p ∧ p ∣ m + i := by
    calc
      _ ↔ hits.card = (Ioc m (m + r)).card := by rw [hsize]
      _ ↔ ∀ x ∈ Ioc m (m + r), 0 < c x := card_filter_eq_iff
      _ ↔ _ := by
        constructor
        · intro h i hi
          obtain ⟨hi1, hi2⟩ := Set.mem_Icc.mp hi
          obtain ⟨p, hp⟩ := card_pos.mp (h (m + i) (mem_Ioc.mpr ⟨by omega, by omega⟩))
          obtain ⟨hpP, hd⟩ := mem_filter.mp hp
          exact ⟨p, hP p hpP, (mem_Ioc.mp (mem_filter.mp hpP).1).1, hd⟩
        · intro h x hx
          obtain ⟨hx1, hx2⟩ := mem_Ioc.mp hx
          obtain ⟨p, hp, hrp, hd⟩ := h (x - m) (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
          rw [Nat.add_sub_of_le hx1.le] at hd
          have hpx := Nat.le_of_dvd (by omega : 0 < x) hd
          exact card_pos.mpr ⟨p, mem_filter.mpr
            ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hrp, hpx.trans hx2⟩, hp⟩, hd⟩⟩
  constructor
  · rintro ⟨t, _, hl⟩ h
    have hlt : (hits.card : ℤ) < (r : ℤ) := lt_of_le_of_lt (depth_bounds moments m r t hr).1 hl
    rw [full.mpr h] at hlt
    exact (lt_irrefl _) hlt
  · intro h
    have hne : hits.card ≠ r := fun he => h (full.mp he)
    have hle : hits.card ≤ r := (card_filter_le _ _).trans_eq hsize
    let t := Nat.log (r + 1) (m + r) / 2
    refine ⟨t, by unfold t; omega, ?_⟩
    have hexact := (depth_bounds moments m r t hr).2 (by unfold t; omega)
    exact lt_of_eq_of_lt hexact (by exact_mod_cast lt_of_le_of_ne hle hne)

theorem converse (moments : H2) (bound : OMA.R_Erdos962_erdos_962_R1.H2) : H1 := by
  intro d hd
  filter_upwards [bound d hd] with n hn
  intro r m hr _ hmn hlog
  apply (strict_iff moments m r hr).mpr
  intro cover
  exact hlog.not_ge (hn r ⟨m, hmn, cover⟩)

theorem main : H1 → H2 → OMA.R_Erdos962_erdos_962_R1.H2 := by
  intro test moments d hd
  filter_upwards [test d hd, eventually_ge_atTop (1 : ℕ)] with n ht hn
  rintro r ⟨m, hmn, cover⟩
  by_contra! hlog
  have hr : 0 < r := by
    by_contra! hz
    rw [show r = 0 by omega, Nat.cast_zero, Real.log_zero] at hlog
    exact hlog.not_ge (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hn)) _)
  have hrm : r ≤ m := by
    obtain ⟨p, _, hlt, hdvd⟩ := cover 1 (Set.mem_Icc.mpr ⟨le_rfl, hr⟩)
    have := Nat.le_of_dvd (Nat.succ_pos m) hdvd
    omega
  exact (strict_iff moments m r hr).mp (ht r m hr hrm hmn hlog) cover

end OMA.R_Erdos962_erdos_962_R1_H2_R2

