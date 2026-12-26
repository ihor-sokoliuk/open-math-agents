import OMAReductions.R_oeis_a038667_R1
import Mathlib

/-!
# A shrinking interval for one subset product

Write c ≤ d for the central pair, and x ≤ y for the products in a
partition. The excess gap satisfies x ((y − x) − (d − c)) = (c − x)(x + d).
This turns the approximation problem into a one-sided search for a
subset product, with no minimization and no complementary product.
The finite comparison extends the lower bound in oeis-a038667.R1.H2.R1.H1
and the central-divisor observation of @bhcir in note 1189140.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_oeis_a038667_R1_H2_R2

open Finset OMA.S_oeis_a038667

/-- One subset product in a shrinking interval below the central divisor. -/
def H1 : Prop :=
  ∀ k N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
    ∃ A ⊆ Icc 1 n,
      let x := ∏ i ∈ A, i
      let c := central n
      let d := n.factorial / c
      0 < x ∧ x ≤ c ∧ k * (c - x) * d < c * (d - c)

/-- Exact finite test before relaxing the interval endpoints. -/
def H2 : Prop :=
  ∀ n : ℕ, b n ≤ a n ∧
    ∀ k : ℕ, k * (a n - b n) < b n ↔
      ∃ A ⊆ Icc 1 n,
        let x := ∏ i ∈ A, i
        let c := central n
        let d := n.factorial / c
        0 < x ∧ x ≤ c ∧ k * (c - x) * (x + d) < x * (d - c)

/-- The interval test at precision 2k+1 gives the exact test at precision k. -/
theorem refine_precision {k c d x : ℕ} (hxc : x ≤ c)
    (h : (2 * k + 1) * (c - x) * d < c * (d - c)) :
    k * (c - x) * (x + d) < x * (d - c) := by
  have cd : c ≤ d := by
    by_contra hn
    rw [Nat.sub_eq_zero_of_le (by omega : d ≤ c), mul_zero] at h
    omega
  refine Nat.lt_of_add_lt_add_right (show _ + (c - x) * (d - c) < _ + (c - x) * (d - c) from ?_)
  calc
    _ ≤ k * (c - x) * (d + d) + (c - x) * d :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hxc.trans cd) d))
        (Nat.mul_le_mul_left _ (Nat.sub_le d c))
    _ = (2 * k + 1) * (c - x) * d := by ring
    _ < c * (d - c) := h
    _ = _ := by rw [← add_mul, Nat.add_sub_of_le hxc]

theorem parent_pointwise {n k : ℕ} (h : b n ≤ a n) :
    ((k : ℤ) + 1) * |1 * (b n : ℤ) - 1 * (a n : ℤ)| < 1 * (a n : ℤ) ↔
    k * (a n - b n) < b n := by
  have d : |(b n : ℤ) - (a n : ℤ)| = ((a n - b n : ℕ) : ℤ) := by
    rw [abs_of_nonpos (by omega), Nat.cast_sub h]
    ring
  simp only [one_mul, d]
  have e : (k + 1) * (a n - b n) < a n ↔ k * (a n - b n) < b n := by
    rw [add_mul, one_mul]
    omega
  exact_mod_cast e

/-- Necessity, by applying the finite test to a minimizing partition. -/
theorem necessary (finite : H2) (parent : OMA.R_oeis_a038667_R1.H2) : H1 := by
  intro k N
  obtain ⟨n, hn, htwo, near⟩ := parent k N
  obtain ⟨lower, test⟩ := finite n
  obtain ⟨A, hA, hx, hxc, hit⟩ := (test k).mp ((parent_pointwise lower).mp near)
  refine ⟨n, hn, htwo, A, hA, hx, hxc, ?_⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    (lt_of_lt_of_le hit (Nat.mul_le_mul_right _ hxc))

theorem main : H1 → H2 → OMA.R_oeis_a038667_R1.H2 := by
  intro approx finite k N
  obtain ⟨n, hn, htwo, A, hA, hx, hxc, hit⟩ := approx (2 * k + 1) N
  obtain ⟨lower, test⟩ := finite n
  exact ⟨n, hn, htwo, (parent_pointwise lower).mpr
    ((test k).mpr ⟨A, hA, hx, hxc, refine_precision hxc hit⟩)⟩

end OMA.R_oeis_a038667_R1_H2_R2

