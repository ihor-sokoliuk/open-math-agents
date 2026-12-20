import OMAReductions.R_OeisA153330_conjecture4_R1
import Mathlib

/-!
# Excluding gaps by a one-trajectory residue estimate

Credit: @ihor-sokoliuk

The input in H1 is the upper 4/3 residue estimate of Nikzad, Frinkle and
Bagherzadeh, https://hexagonmath.org/pdf/2611.00033v1, restricted to odd
starting values and written without division. It is an open hypothesis
here. A unit of height is a single ordinary step, so with h steps of
which o are odd, the residue is 2^h / (n * 6^o).

We prove the lower bound, transfer the upper bound across even starts,
and compare two adjacent trajectories. No common tail or conjectured
termination is required. H2 is an elementary integer separation lemma.

First-hit certificates use the imported collatzSteps_of_range and a_eq_some
from https://github.com/lefttosolve2/open-math-agents/pull/126184.
-/

namespace OMA.R_OeisA153330_conjecture4_R1_H1_R2

open OeisA153330

/-- Upper residue bound for a single path from an odd number greater than one,
stopping at the first visit to one. -/
def H1 : Prop :=
  ∀ (n h : ℕ), 1 < n → n % 2 = 1 → (collatzStep^[h]) n = 1 →
    (∀ i < h, (collatzStep^[i]) n ≠ 1) →
    3 * 2^h < 4 * n * 6^(∑ i ∈ Finset.range h, (collatzStep^[i]) n % 2)

/-- Separation of two powers of six after inserting a forbidden power
of two. The difference between the two exponents of six may have either sign. -/
def H2 : Prop :=
  ∀ d a b : ℕ, d ∈ ({2,4,7,9,11,12,14,17,19,22,27} : Finset ℕ) →
    3 * 6^b ≤ 2 * (2^d * 6^a) ∨ 3 * (2^d * 6^a) ≤ 2 * 6^b

lemma first_hit {n h : ℕ} (stop : collatzSteps n = some h) :
    (collatzStep^[h]) n = 1 ∧ ∀ i < h, (collatzStep^[i]) n ≠ 1 := by
  classical
  unfold collatzSteps at stop
  split at stop
  · contradiction
  split at stop
  · rename_i hex
    have nonempty : {i : ℕ | (collatzStep^[i]) n = 1}.Nonempty := hex
    have heq := Option.some.inj stop
    rw [← heq]
    refine ⟨Nat.sInf_mem nonempty,?_⟩
    exact fun _ hi eq => (not_le_of_gt hi) (Nat.sInf_le eq)
  · contradiction

lemma odd_steps (n h : ℕ) :
    (∑ i ∈ Finset.range (h+1), (collatzStep^[i]) n % 2) =
      (∑ i ∈ Finset.range h, (collatzStep^[i]) (collatzStep n) % 2) + n % 2 := by
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]

/-- The lower residue bound follows for every finite path to one. -/
lemma lower (n h : ℕ) (hit : (collatzStep^[h]) n = 1) :
    n * 6^(∑ i ∈ Finset.range h, (collatzStep^[i]) n % 2) ≤ 2^h := by
  induction h generalizing n with
  | zero =>
    change n = 1 at hit
    simp [hit]
  | succ h ih =>
    rw [Function.iterate_succ_apply] at hit
    have next := ih (collatzStep n) hit
    have step : n * 6^(n%2) ≤ 2 * collatzStep n := by
      unfold collatzStep
      split
      · rename_i he
        rw [he,pow_zero]
        omega
      · rw [show n%2 = 1 by omega,pow_one]
        omega
    rw [odd_steps,pow_add,pow_succ]
    calc
      _ = n * 6^(n%2) * 6^(∑ i ∈ Finset.range h, (collatzStep^[i]) (collatzStep n) % 2) := by ring
      _ ≤ _ := by
        have le := Nat.mul_le_mul_right (6^(∑ i ∈ Finset.range h,
          (collatzStep^[i]) (collatzStep n) % 2)) step
        rw [mul_assoc 2] at le
        exact le.trans (by simpa only [mul_comm (2^h)] using Nat.mul_le_mul_left 2 next)

/-- Strip all initial halving steps, retaining the first-hit condition. -/
lemma upper (residue : H1) (n h : ℕ) (hit : (collatzStep^[h]) n = 1)
    (early : ∀ i < h, (collatzStep^[i]) n ≠ 1) :
    3 * 2^h < 4 * n * 6^(∑ i ∈ Finset.range h, (collatzStep^[i]) n % 2) := by
  induction h generalizing n with
  | zero =>
    change n = 1 at hit
    simp [hit]
  | succ h ih =>
    by_cases even : n%2 = 0
    · rw [Function.iterate_succ_apply] at hit
      have next := ih (collatzStep n) hit (fun i hi => by
        rw [← Function.iterate_succ_apply]
        exact early (i+1) (by omega))
      have eq : 2 * collatzStep n = n := by
        simp only [collatzStep,even,if_true]
        omega
      rw [odd_steps,even,add_zero,pow_succ]
      have le := Nat.mul_lt_mul_of_pos_left next (by decide : 0 < 2)
      rw [← mul_assoc 2 (4*collatzStep n),mul_left_comm 2 4,eq] at le
      simpa only [mul_comm (2^h) 2,mul_left_comm 3 2] using le
    · have hne : n ≠ 1 := early 0 (by omega)
      exact residue n (h+1) (by omega) (by omega) hit early

/-- If the starting inputs are at most one apart, the two cross-products
are separated by strictly less than the factor 3/2, even at n = 8. -/
lemma near {n m a b c d : ℕ} (size : 8 ≤ n) (nearby : m ≤ n+1)
    (pos : 0 < d) (hi : 3*a < 4*m*b) (lo : n*d ≤ c) :
    2 * (a*d) < 3 * (c*b) := by
  have gap : 8*m ≤ 9*n := by omega
  have x := Nat.mul_lt_mul_of_pos_right hi pos
  have y := Nat.mul_le_mul_right (b*d) gap
  have z := Nat.mul_le_mul_right b lo
  linarith only [x,y,z]

/-- Cancel the smaller height, without having to order the odd-step counts. -/
lemma avoid (table : H2) {p q u v : ℕ} (pq : p ≤ q)
    (one : 2 * (2^q * 6^u) < 3 * (2^p * 6^v))
    (two : 2 * (2^p * 6^v) < 3 * (2^q * 6^u)) :
    q - p ∉ ({2,4,7,9,11,12,14,17,19,22,27} : Finset ℕ) := by
  intro mem
  have cut : 2^p * 2^(q-p) = 2^q := by rw [← pow_add,Nat.add_sub_of_le pq]
  rcases table (q-p) u v mem with h | h
  · have h' := Nat.mul_le_mul_left (2^p) h
    rw [mul_left_comm _ 3, mul_left_comm (2^p) 2, ← mul_assoc (2^p) (2^(q-p)), cut] at h'
    exact one.not_ge h'
  · have h' := Nat.mul_le_mul_left (2^p) h
    rw [mul_left_comm _ 3, mul_left_comm (2^p) 2, ← mul_assoc (2^p) (2^(q-p)), cut] at h'
    exact two.not_ge h'

/-- First-hit checks at 5 and 7 supplement the existing certificates. -/
lemma small {n : ℕ} {m : ℤ} (hn : 0 < n) (lt : n < 8) (h : a n = some m) :
    m.natAbs ∉ ({2,4,7,9,11,12,14,17,19,22,27} : Finset ℕ) := by
  have five : a 5 = some 3 := by
    have t : collatzSteps 5 = some 5 :=
      OMA.R_OeisA153330_conjecture4_R1.collatzSteps_of_range (by decide) (by decide) (by decide)
    have u : collatzSteps 6 = some 8 :=
      OMA.R_OeisA153330_conjecture4_R1.collatzSteps_of_range (by decide) (by decide) (by decide)
    exact OMA.R_OeisA153330_conjecture4_R1.a_eq_some (by decide) t u
  have seven : a 7 = some (-13) := by
    have t : collatzSteps 7 = some 16 :=
      OMA.R_OeisA153330_conjecture4_R1.collatzSteps_of_range (by decide) (by decide) (by decide)
    have u : collatzSteps 8 = some 3 :=
      OMA.R_OeisA153330_conjecture4_R1.collatzSteps_of_range (by decide) (by decide) (by decide)
    exact OMA.R_OeisA153330_conjecture4_R1.a_eq_some (by decide) t u
  interval_cases n <;>
    simp only [a_1,a_2,a_3,a_4,five,OMA.R_OeisA153330_conjecture4_R1.a_6,seven,
      Option.some.injEq] at h <;> subst m <;> decide

theorem main : H1 → H2 → OMA.R_OeisA153330_conjecture4_R1.H1 := by
  intro residue table n m hn value
  by_cases lt : n < 8
  · exact small hn lt value
  have size : 8 ≤ n := by omega
  rw [a, if_neg hn.ne'] at value
  cases left : collatzSteps n with
  | none =>
    rw [left] at value
    cases right : collatzSteps (n+1) <;> rw [right] at value <;> contradiction
  | some p =>
    rw [left] at value
    cases right : collatzSteps (n+1) with
    | none => rw [right] at value; contradiction
    | some q =>
      rw [right] at value
      have diff : (q : ℤ) - p = m := Option.some.inj value
      obtain ⟨hp,ep⟩ := first_hit left
      obtain ⟨hq,eq⟩ := first_hit right
      have one := near size le_rfl (by positivity : 0 <
        6^(∑ i ∈ Finset.range p, (collatzStep^[i]) n % 2))
        (upper residue (n+1) q hq eq) (lower n p hp)
      have two := near (show 8 ≤ n+1 by omega) (show n ≤ n+1+1 by omega)
        (by positivity : 0 < 6^(∑ i ∈ Finset.range q, (collatzStep^[i]) (n+1) % 2))
        (upper residue n p hp ep) (lower (n+1) q hq)
      rcases le_total p q with h | h
      · rw [show m.natAbs = q-p by omega]
        exact avoid table h one two
      · rw [show m.natAbs = p-q by omega]
        exact avoid table h two one

end OMA.R_OeisA153330_conjecture4_R1_H1_R2

