import OMAReductions.R_oeis_a299537_R1
import Mathlib

/-!
# Two bounded searches at the same odd radius

Credit: @ihor-sokoliuk

The scale-one search is equivalent to positivity of a(n), and the
scale-two search treats the original odd argument. At either scale,
one triangular range of exponents suffices. The tests use only two
candidate slopes per exponent difference, with no duplicate at j=1.
-/

namespace OMA.R_oeis_a299537_R1_H3_R2

open OMA.S_oeis_a299537

-- Credit: @pankajarm for the earlier unbounded pair and remainder formulation.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d348defbabeb495818092e3f848e7da06209b801/reductions/oeis-a299537.R1.H3.R1.H2.R1.lean
/-- The remaining existence problem is indexed by odd radii only.
The original argument 2 is discharged separately. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ∀ s : ℕ, s = 1 ∨ s = 2 →
    ∃ i j : ℕ, i + j ≤ Nat.log 4 (Nat.sqrt (10 * n ^ 2) / s) ∧
      ∃ c ∈ ({(4 ^ j - 1) / 3} ∪ (if 2 ≤ j then {4 ^ j - 3} else ∅) : Finset ℕ),
        let u := s * 4 ^ i
        let D := u ^ 2 * (1 + c ^ 2)
        let R := n ^ 2 - D
        D ≤ n ^ 2 ∧
        (s = 1 → i = 0 → c = 0) ∧
        (c = 0 → Even u → (n - u) % 4 = 1) ∧
        (∀ p ∈ c.primeFactors, p % 4 = 3 → p ∣ n ^ 2 - u ^ 2 → p ^ 2 ∣ n ^ 2 - u ^ 2) ∧
        ∀ p ∈ R.primeFactors, p % 4 = 3 → Even (padicValNat p R)

/-- The bounded search is exact for either scale at every odd radius. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → ∀ s : ℕ, s = 1 ∨ s = 2 →
    ((∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2 ∧
      (∃ i : ℕ, x = s * 4 ^ i ∨ y = s * 4 ^ i) ∧ ∃ k : ℕ, x + 3 * y = s * 4 ^ k) ↔
    ∃ i j : ℕ, i + j ≤ Nat.log 4 (Nat.sqrt (10 * n ^ 2) / s) ∧
      ∃ c ∈ ({(4 ^ j - 1) / 3} ∪ (if 2 ≤ j then {4 ^ j - 3} else ∅) : Finset ℕ),
        let u := s * 4 ^ i
        let D := u ^ 2 * (1 + c ^ 2)
        let R := n ^ 2 - D
        D ≤ n ^ 2 ∧
        (s = 1 → i = 0 → c = 0) ∧
        (c = 0 → Even u → (n - u) % 4 = 1) ∧
        (∀ p ∈ c.primeFactors, p % 4 = 3 → p ∣ n ^ 2 - u ^ 2 → p ^ 2 ∣ n ^ 2 - u ^ 2) ∧
        ∀ p ∈ R.primeFactors, p % 4 = 3 → Even (padicValNat p R))

-- Credit: @PieLord757 for the imported power-of-four and square lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d348defbabeb495818092e3f848e7da06209b801/reductions/oeis-a299537.R1.lean
open OMA.R_oeis_a299537_R1 (sq_mod4 le_of_sq_le)

lemma double_power (x : ℕ) : IsPow4 (2 * x) ↔ ∃ i : ℕ, x = 2 * 4 ^ i := by
  constructor
  · rintro ⟨i, h⟩
    cases i with
    | zero => rw [pow_zero] at h; omega
    | succ i => rw [pow_succ] at h; exact ⟨i, by omega⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i + 1, by ring⟩

lemma scaled (n : ℕ) :
    (∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2 ∧
      (IsPow4 (2 * x) ∨ IsPow4 (2 * y)) ∧ IsPow4 (2 * (x + 3 * y))) ↔
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2 ∧
      (∃ i : ℕ, x = 2 * 4 ^ i ∨ y = 2 * 4 ^ i) ∧ ∃ k : ℕ, x + 3 * y = 2 * 4 ^ k := by
  simp only [double_power, exists_or]

-- Credit: @loisperrigon, note 1202110, for the even halving observation.
-- Credit: @pankajarm for the earlier unbounded pair and remainder formulation.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d348defbabeb495818092e3f848e7da06209b801/reductions/oeis-a299537.R1.H3.R1.H2.R1.lean
/-- The linear-form requirement first makes both marked entries even.
Reduction modulo four then forces both unmarked entries to be even. -/
lemma halve (n : ℕ) :
    (∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (2 * n) ^ 2 ∧
      (IsPow4 (2 * x) ∨ IsPow4 (2 * y)) ∧ IsPow4 (2 * (x + 3 * y))) ↔
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2 ∧
      (∃ i : ℕ, x = 1 * 4 ^ i ∨ y = 1 * 4 ^ i) ∧ ∃ k : ℕ, x + 3 * y = 1 * 4 ^ k := by
  rw [scaled]
  constructor
  · rintro ⟨x, y, z, w, he, ⟨i, hi⟩, k, hk⟩
    have hx : 2 ∣ x := by omega
    have hy : 2 ∣ y := by omega
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    have hz : 2 ∣ z ∧ 2 ∣ w := by
      rw [mul_pow, mul_pow, mul_pow] at he
      rcases sq_mod4 z with h | h <;> rcases sq_mod4 w with g | g <;> omega
    obtain ⟨⟨z, rfl⟩, ⟨w, rfl⟩⟩ := hz
    refine ⟨x, y, z, w, ?_, ⟨i, by omega⟩, k, by omega⟩
    simp only [mul_pow] at he
    omega
  · rintro ⟨x, y, z, w, he, ⟨i, hi⟩, k, hk⟩
    refine ⟨2 * x, 2 * y, 2 * z, 2 * w, ?_, ⟨i, by omega⟩, k, by omega⟩
    simp only [mul_pow]
    omega

/-- The order convention z ≤ w has no effect on positivity. -/
lemma positive (n : ℕ) : 0 < a n ↔
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2 ∧
      (∃ i : ℕ, x = 1 * 4 ^ i ∨ y = 1 * 4 ^ i) ∧ ∃ k : ℕ, x + 3 * y = 1 * 4 ^ k := by
  classical
  rw [a, Finset.card_pos]
  constructor
  · rintro ⟨⟨x, y, z, w⟩, h⟩
    obtain ⟨_, he, _, hp, hq⟩ := Finset.mem_filter.mp h
    refine ⟨x, y, z, w, he, ?_, ?_⟩
    · rcases hp with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact ⟨i, Or.inl (by rw [one_mul]; exact hi)⟩
      · exact ⟨i, Or.inr (by rw [one_mul]; exact hi)⟩
    · simpa only [one_mul, IsPow4] using hq
  · rintro ⟨x, y, z, w, he, ⟨i, hi⟩, k, hk⟩
    have hx : x ≤ n := le_of_sq_le (by omega)
    have hy : y ≤ n := le_of_sq_le (by omega)
    have hz : z ≤ n := le_of_sq_le (by omega)
    have hw : w ≤ n := le_of_sq_le (by omega)
    simp only [one_mul] at hi hk
    have hpow : IsPow4 x ∨ IsPow4 y := hi.imp (fun h ↦ ⟨i, h⟩) (fun h ↦ ⟨i, h⟩)
    rcases le_total z w with ord | ord
    · refine ⟨(x,y,z,w), Finset.mem_filter.mpr ⟨?_, he, ord, hpow, ⟨k, hk⟩⟩⟩
      simp only [Finset.mem_product, Finset.mem_range]; omega
    · refine ⟨(x,y,w,z), Finset.mem_filter.mpr ⟨?_, ?_, ord, hpow, ⟨k, hk⟩⟩⟩
      · simp only [Finset.mem_product, Finset.mem_range]; omega
      · change x ^ 2 + y ^ 2 + w ^ 2 + z ^ 2 = n ^ 2
        omega

lemma even_iff (n : ℕ) : 0 < a n ↔
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (2 * n) ^ 2 ∧
      (IsPow4 (2 * x) ∨ IsPow4 (2 * y)) ∧ IsPow4 (2 * (x + 3 * y)) :=
  (positive n).trans (halve n).symm

/-- At the endpoint m=1 of the scale-one problem,
the odd-radius solution (1,0,0,0) doubles to (2,0,0,0). -/
lemma first_odd : 0 < a 1 := by
  exact (positive 1).mpr ⟨1, 0, 0, 0, by norm_num,
    ⟨0, Or.inl (by norm_num)⟩, 0, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a299537_R1.H3 := by
  intro search test n hn h4
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    have hm : Odd m := Nat.odd_iff.mpr (by omega)
    by_cases eq : m = 1
    · subst m
      exact (even_iff 1).mp first_odd
    exact (halve m).mpr ((test m hm 1 (Or.inl rfl)).mpr
      (search m hm (by omega) 1 (Or.inl rfl)))
  · have ho : Odd n := Nat.odd_iff.mpr (by omega)
    exact (scaled n).mpr ((test n ho 2 (Or.inr rfl)).mpr
      (search n ho hn 2 (Or.inr rfl)))

/-- Both searches are necessary, in particular the scale-one branch
requires exactly the odd-radius positivity problem. -/
lemma exact_search (test : H2) : OMA.R_oeis_a299537_R1.H3 ↔ H1 := by
  refine ⟨?_, fun h ↦ main h test⟩
  intro original n ho hn s scale
  have odd := Nat.odd_iff.mp ho
  apply (test n ho s scale).mp
  rcases scale with rfl | rfl
  · exact (halve n).mp (original (2 * n) (by omega) (by omega))
  · exact (scaled n).mp (original n (by omega) (by omega))

end OMA.R_oeis_a299537_R1_H3_R2

