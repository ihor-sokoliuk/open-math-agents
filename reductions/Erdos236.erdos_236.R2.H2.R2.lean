import OMAReductions.R_Erdos236_erdos_236_R2
import Mathlib

/-!
# Dyadic prime intersections for the integer core of Erdős 236

We use the integer formulation in R2. The sibling H2.R1 studies
pairs at a fixed separation. Here the remaining bound concerns large
sets of shifts on a whole dyadic block. The change of
base absorbs all the discarded small sets. Exponent zero is included.

Parent source
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos236.erdos_236.R2.lean
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_Erdos236_erdos_236_R2_H2_R2

open Finset

/-- Only sets whose weight exceeds the size of the dyadic block remain. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ L ≥ N,
    (∑ S ∈ ((range (L+1)).powerset.filter fun S => 2^L < B^S.card),
      B^S.card * ((Ico (2^L) (2^(L+1))).filter fun n => ∀ k ∈ S, Nat.Prime (n - 2^k)).card) ≤ 4^L

/-- Exact expansion of an exponential moment into simultaneous-prime counts. -/
def H2 : Prop :=
  ∀ B L : ℕ, (∑ n ∈ Ico (2^L) (2^(L+1)), (B+1)^Erdos236.f n) =
    ∑ S ∈ (range (L+1)).powerset,
      B^S.card * ((Ico (2^L) (2^(L+1))).filter fun n => ∀ k ∈ S, Nat.Prime (n - 2^k)).card

theorem block_card (L : ℕ) : (Ico (2^L) (2^(L+1)) : Finset ℕ).card = 2^L := by
  rw [Nat.card_Ico, pow_succ]
  omega

theorem base_bound (B : ℕ) : B + 1 ≤ 2^B := by
  induction B with
  | zero => decide
  | succ B ih => rw [pow_succ]; omega

theorem necessary_full (expand : H2) (core : OMA.R_Erdos236_erdos_236_R2.H2) :
    ∀ B : ℕ, ∃ N : ℕ, ∀ L ≥ N,
    (∑ S ∈ (range (L+1)).powerset,
      B^S.card * ((Ico (2^L) (2^(L+1))).filter fun n => ∀ k ∈ S, Nat.Prime (n - 2^k)).card) ≤ 4^L := by
  intro B
  obtain ⟨N, hN⟩ := core B
  refine ⟨N, fun L hL => ?_⟩
  rw [← expand B L]
  calc
    _ ≤ ∑ _n ∈ (Ico (2^L) (2^(L+1)) : Finset ℕ), (2:ℕ)^L := by
      apply sum_le_sum
      intro n hn
      obtain ⟨lo, hi⟩ := mem_Ico.mp hn
      have h := hN n (by have := base_bound L; omega)
      rw [Nat.log_eq_of_pow_le_of_lt_pow lo hi] at h
      calc
        _ ≤ (2^B)^Erdos236.f n := Nat.pow_le_pow_left (base_bound B) _
        _ = 2^(B * Erdos236.f n) := (pow_mul _ _ _).symm
        _ ≤ 2^L := Nat.pow_le_pow_right Nat.zero_lt_two h
    _ = 4^L := by
      rw [sum_const, smul_eq_mul, block_card, ← mul_pow]; norm_num

/-- Any fixed exponential budget with base greater than one suffices.
Use B + 1 equal to the budget base raised to the desired precision. -/
theorem from_full (expand : H2) {A : ℕ} (ha : 1 < A)
    (bound : ∀ B : ℕ, ∃ N : ℕ, ∀ L ≥ N,
    (∑ S ∈ (range (L+1)).powerset,
      B^S.card * ((Ico (2^L) (2^(L+1))).filter fun n => ∀ k ∈ S, Nat.Prime (n - 2^k)).card) ≤ A^L) :
    OMA.R_Erdos236_erdos_236_R2.H2 := by
  intro M
  let B := A^M - 1
  have base : B+1 = A^M := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
  obtain ⟨N, hN⟩ := bound B
  refine ⟨2^N, fun n hn => ?_⟩
  let L := Nat.log 2 n
  have late : N ≤ L := Nat.le_log_of_pow_le Nat.one_lt_two hn
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by positivity) hn).ne'
  have mem : n ∈ Ico (2^L) (2^(L+1)) :=
    mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hn0, Nat.lt_pow_succ_log_self Nat.one_lt_two n⟩
  have total := hN L late
  rw [← expand B L] at total
  apply (pow_le_pow_iff_right₀ ha).mp
  rw [pow_mul, ← base]
  exact (single_le_sum (f := fun m => (B+1)^Erdos236.f m) (fun _ _ => Nat.zero_le _) mem).trans total

/-- In particular the full moment criterion at base four is exact. -/
theorem full_iff (expand : H2) :
    OMA.R_Erdos236_erdos_236_R2.H2 ↔ ∀ B : ℕ, ∃ N : ℕ, ∀ L ≥ N,
    (∑ S ∈ (range (L+1)).powerset,
      B^S.card * ((Ico (2^L) (2^(L+1))).filter fun n => ∀ k ∈ S, Nat.Prime (n - 2^k)).card) ≤ 4^L :=
  ⟨necessary_full expand, from_full expand (A := 4) (by decide)⟩

theorem small_budget (B L : ℕ) :
    (∑ S ∈ ((range (L+1)).powerset.filter fun S => ¬ 2^L < B^S.card),
      B^S.card * ((Ico (2^L) (2^(L+1))).filter fun n => ∀ k ∈ S, Nat.Prime (n - 2^k)).card) ≤ 2 * 8^L := by
  calc
    _ ≤ ∑ _S ∈ ((range (L+1)).powerset.filter fun S => ¬ 2^L < B^S.card), (2:ℕ)^L * 2^L := by
      apply sum_le_sum
      intro S hS
      apply Nat.mul_le_mul (le_of_not_gt (mem_filter.mp hS).2)
      exact (card_filter_le _ _).trans (block_card L).le
    _ ≤ ((range (L+1)).powerset).card * (2^L * 2^L) := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_filter_le _ _)
    _ = 2 * 8^L := by
      rw [card_powerset, card_range, pow_succ]
      calc
        _ = 2 * (2^L * (2^L * 2^L)) := by ring
        _ = 2 * 8^L := by rw [← mul_pow, ← mul_pow]; norm_num

theorem partition (B L : ℕ) :
    (∑ S ∈ ((range (L+1)).powerset.filter fun S => 2^L < B^S.card),
      B^S.card * ((Ico (2^L) (2^(L+1))).filter fun n => ∀ k ∈ S, Nat.Prime (n - 2^k)).card) +
    (∑ S ∈ ((range (L+1)).powerset.filter fun S => ¬ 2^L < B^S.card),
      B^S.card * ((Ico (2^L) (2^(L+1))).filter fun n => ∀ k ∈ S, Nat.Prime (n - 2^k)).card) =
    ∑ S ∈ (range (L+1)).powerset,
      B^S.card * ((Ico (2^L) (2^(L+1))).filter fun n => ∀ k ∈ S, Nat.Prime (n - 2^k)).card :=
  sum_filter_add_sum_filter_not _ _ _

theorem necessary (expand : H2) (core : OMA.R_Erdos236_erdos_236_R2.H2) : H1 := by
  intro B
  obtain ⟨N, hN⟩ := necessary_full expand core B
  refine ⟨N, fun L hL => ?_⟩
  have h := hN L hL
  rw [← partition] at h
  exact le_trans (Nat.le_add_right _ _) h

theorem main : H1 → H2 → OMA.R_Erdos236_erdos_236_R2.H2 := by
  intro large expand
  apply from_full expand (A := 16) (by decide)
  intro B
  obtain ⟨N, hN⟩ := large B
  refine ⟨max N 2, fun L hL => ?_⟩
  rw [← partition]
  apply (Nat.add_le_add (hN L (by omega)) (small_budget B L)).trans
  have h4 : 4^L ≤ 8^L := Nat.pow_le_pow_left (by decide) _
  have h2 : 4 ≤ 2^L := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 2 ≤ L)
  calc
    _ ≤ 4 * 8^L := by omega
    _ ≤ 2^L * 8^L := Nat.mul_le_mul_right _ h2
    _ = 16^L := by rw [← mul_pow]; norm_num

end OMA.R_Erdos236_erdos_236_R2_H2_R2

