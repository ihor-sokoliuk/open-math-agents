import OMAReductions.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1
import Mathlib

/-!
# Prime powers in short blocks of near-square values

Use the three residue classes in the
[parent reduction](PrimesAndPerfectSquares.infinite_prime_sq_add_one.R1.lean).
For Q = 2^(3h) and Q ≤ q < 2Q all three values lie strictly between
100 Q² and 400 Q². Thus a prime base at least five can contribute
only once across all three families. Each composite prime power
contributes at most one third to the normalized von Mangoldt mass.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1_H2_R2

open Finset ArithmeticFunction
open scoped ArithmeticFunction

/-- The analytic input only concerns normalized mass on unbounded blocks. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ h ≥ M,
    let Q : ℕ := 2^(3*h)
    let S := ((Ico Q (2*Q)) ×ˢ ({0, 4, 6} : Finset ℕ)).image
      (fun z => (10*z.1 + z.2)^2 + 1)
    ((2^(2*h+1) : ℕ) : ℝ) < 3 * (∑ v ∈ S, Λ v / Real.log v)

/-- A uniform exceptional-set estimate. No factor for the number of possible
exponents is needed in a multiplicative interval of ratio four. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (U H : ℕ),
    (∀ v ∈ S, U < v ∧ v < 4*U ∧ v < (4*H)^3 ∧
      ∃ x : ℕ, 0 < x ∧ x % 2 = 0 ∧ v = x^2+1) →
    (S.filter fun v => IsPrimePow v ∧ ¬ v.Prime).card ≤ H

theorem exponent_bound {x p e : ℕ} (hx : 0 < x) (hp : p.Prime) (he : 0 < e)
    (eq : x^2+1 = p^e) (comp : ¬(x^2+1).Prime) : 3 ≤ e := by
  by_contra! h
  interval_cases e
  · rw [pow_one] at eq
    exact comp (eq.symm ▸ hp)
  · have lt : x < p := by nlinarith
    have le : x + 1 ≤ p := by omega
    nlinarith [Nat.pow_le_pow_left le 2]

theorem weight_bound {v : ℕ} (hv : ∃ x : ℕ, 0 < x ∧ x % 2 = 0 ∧ v = x^2+1) :
    3 * (Λ v / Real.log v) ≤ (if v.Prime then 3 else 0 : ℝ) +
      (if IsPrimePow v ∧ ¬ v.Prime then 1 else 0 : ℝ) := by
  by_cases pr : v.Prime
  · have pos : 0 < Real.log (v : ℝ) := Real.log_pos (by exact_mod_cast pr.one_lt)
    simp [pr, vonMangoldt_apply_prime pr, pos.ne']
  by_cases pp : IsPrimePow v
  · rw [if_neg pr, if_pos ⟨pp, pr⟩, zero_add]
    obtain ⟨p, e, hp, he, eq⟩ := (isPrimePow_nat_iff v).mp pp
    obtain ⟨x, hx, _, hv⟩ := hv
    have he3 := exponent_bound hx hp he (hv.symm.trans eq.symm) (hv ▸ pr)
    have hp0 : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    rw [← eq, vonMangoldt_apply_pow he.ne', vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
    have he' : (3 : ℝ) ≤ e := by exact_mod_cast he3
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_right he' hp0.le
  simp [vonMangoldt_eq_zero_iff.mpr pp, pp, pr]

/-- A lower bound on the number of distinct prime values. -/
theorem quantitative (count : H2) (S : Finset ℕ) (U H : ℕ)
    (h : ∀ v ∈ S, U < v ∧ v < 4*U ∧ v < (4*H)^3 ∧
      ∃ x : ℕ, 0 < x ∧ x % 2 = 0 ∧ v = x^2+1) :
    3 * (∑ v ∈ S, Λ v / Real.log v) ≤ 3 * ((S.filter Nat.Prime).card : ℝ) + H := by
  rw [mul_sum]
  calc
    _ ≤ ∑ v ∈ S, ((if v.Prime then 3 else 0 : ℝ) +
        (if IsPrimePow v ∧ ¬ v.Prime then 1 else 0 : ℝ)) :=
      sum_le_sum fun v hv => weight_bound (h v hv).2.2.2
    _ = 3 * ((S.filter Nat.Prime).card : ℝ) + ((S.filter fun v => IsPrimePow v ∧ ¬ v.Prime).card : ℝ) := by
      rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm]
    _ ≤ _ := add_le_add_right (by exact_mod_cast count S U H h) _

theorem block_bounds (h : ℕ) :
    let Q : ℕ := 2^(3*h)
    let H : ℕ := 2^(2*h+1)
    let U := 100 * Q^2
    let S := ((Ico Q (2*Q)) ×ˢ ({0, 4, 6} : Finset ℕ)).image
      (fun z => (10*z.1 + z.2)^2 + 1)
    ∀ v ∈ S, U < v ∧ v < 4*U ∧ v < (4*H)^3 ∧
      ∃ x : ℕ, 0 < x ∧ x % 2 = 0 ∧ v = x^2+1 := by
  intro Q H U S v hv
  obtain ⟨⟨q, i⟩, hm, rfl⟩ := mem_image.mp hv
  obtain ⟨hq, hi⟩ := mem_product.mp hm
  obtain ⟨l, u⟩ := mem_Ico.mp hq
  simp only [mem_insert, mem_singleton] at hi
  have pos : 0 < Q := by unfold Q; positivity
  have size : (4*H)^3 = 512*Q^2 := by
    unfold H Q
    rw [pow_succ 2 (2*h), show 4 * (2^(2*h) * 2) = 8 * 2^(2*h) by ring, mul_pow,
      ← pow_mul 2 (2*h) 3, ← pow_mul 2 (3*h) 2, show 2*h*3 = 3*h*2 by ring]; norm_num
  have lo : 10*Q ≤ 10*q+i := by omega
  have up' : 10*q+i+1 ≤ 20*Q := by omega
  have even : (10*q+i) % 2 = 0 := by omega
  have lt : (10*q+i)^2+1 < 4*U := by
    unfold U
    nlinarith [Nat.pow_le_pow_left up' 2]
  refine ⟨?_, lt, lt.trans ?_, 10*q+i, by omega, even, rfl⟩
  · unfold U
    nlinarith [Nat.pow_le_pow_left lo 2]
  · unfold U
    rw [size]
    nlinarith

theorem main : H1 → H2 → OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1.H2 := by
  intro mass count M
  obtain ⟨h, hm, lower⟩ := mass M
  let Q : ℕ := 2^(3*h)
  let S := ((Ico Q (2*Q)) ×ˢ ({0, 4, 6} : Finset ℕ)).image
      (fun z => (10*z.1 + z.2)^2 + 1)
  have upper := quantitative count S (100*Q^2) (2^(2*h+1)) (block_bounds h)
  have prime : 0 < (S.filter Nat.Prime).card := by
    have e := lt_of_lt_of_le lower upper
    by_contra! hc
    rw [Nat.eq_zero_of_le_zero hc, Nat.cast_zero, mul_zero, zero_add] at e
    exact (lt_irrefl _ e)
  obtain ⟨v, hv⟩ := card_pos.mp prime
  obtain ⟨hv, pr⟩ := mem_filter.mp hv
  obtain ⟨⟨q, i⟩, hmem, rfl⟩ := mem_image.mp hv
  obtain ⟨hq, hi⟩ := mem_product.mp hmem
  have le : M ≤ q := by
    have t (k : ℕ) : k < 2^k := by
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    exact le_trans (show M ≤ Q by unfold Q; have := t (3*h); omega) (mem_Ico.mp hq).1
  refine ⟨q, le, ?_⟩
  simp only [mem_insert, mem_singleton] at hi
  change ((10*q+i)^2+1).Prime at pr
  rcases hi with rfl | rfl | rfl
  · left
    rwa [show 100*q^2+1 = (10*q+0)^2+1 by ring]
  · right; left
    rwa [show 100*q^2+80*q+17 = (10*q+4)^2+1 by ring]
  · right; right
    rwa [show 100*q^2+120*q+37 = (10*q+6)^2+1 by ring]

end OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1_H2_R2

