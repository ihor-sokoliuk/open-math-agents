import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R1_H2_R1
import Mathlib

/-!
# A clipped dispersion and missing difference criterion for pinned Sidon sets

Credit: @ihor-sokoliuk

Use the parent convention for windows, including one final empty window.
Source of the sliding window argument and the restrictions on A
https://github.com/lefttosolve2/open-math-agents/blob/2c0cd9382f4b43e4d2d51d8d69c019229f2345d8/reductions/Erdos30.erdos_30.variants.O_one.R1.H2.R1.lean

The open input H1 counts only moderate contributions to dispersion, plus
the total weight of missing short differences. H2 is an exact identity
for arbitrary Sidon sets and arbitrary widths, proved in the companion.
-/

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R1_H2_R1_H1_R1

/-- Sufficient lower estimate. The difference of counts is truncated in ℕ, so
each unordered pair contributes in at most one direction. -/
def H1 : Prop :=
  ∃ c : ℕ, ∀ M k : ℕ, 441 ≤ k → M < 4 * k ^ 2 →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M → IsSidon (A : Set ℕ) → A.card = 2 * k →
      1 ∈ A → M ∈ A →
      2 * (A.filter (· ≤ M / 2)).card < 3 * k →
      2 * (A.filter (M / 2 < ·)).card < 3 * k →
      (A.filter (fun x ↦ M / 4 < x ∧ x ≤ 3 * M / 4)).card ≤ k →
      let w := k * Nat.sqrt k
      let J := Finset.Icc 1 (M + w)
      let a (j : ℕ) := (A.filter fun x ↦ j < x + w ∧ x ≤ j).card
      let P := (A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.2 - p.1 < w
      let U := ∑ z ∈ Finset.range w \ P.image (fun p ↦ w - (p.2 - p.1)), z
      let V := ∑ i ∈ J, ∑ j ∈ J, min ((a i - a j) ^ 2) k
      w ^ 3 + 8 * k ^ 3 * w ≤ V + 2 * (M + w) * U + c * (2 * k) * w ^ 2

/-- Exact first and second moments. The missing width zero contributes nothing. -/
def H2 : Prop :=
  ∀ (M w : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 M → IsSidon (A : Set ℕ) →
    let J := Finset.Icc 1 (M + w)
    let a (j : ℕ) := (A.filter fun x ↦ j < x + w ∧ x ≤ j).card
    let P := (A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.2 - p.1 < w
    let U := ∑ z ∈ Finset.range w \ P.image (fun p ↦ w - (p.2 - p.1)), z
    (∑ j ∈ J, a j) = w * A.card ∧
    (∑ j ∈ J, (a j) ^ 2) + 2 * U + w = w * (A.card + w)

lemma two_directions (x y : ℕ) :
    (x - y) ^ 2 + (y - x) ^ 2 + 2 * x * y = x ^ 2 + y ^ 2 := by
  rcases le_total x y with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le h, Nat.add_sub_cancel_left]
    ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le h, Nat.add_sub_cancel_left]
    ring

/-- Exact slack in the finite Cauchy inequality, without division by two. -/
lemma dispersion (J : Finset ℕ) (a : ℕ → ℕ) :
    (∑ i ∈ J, ∑ j ∈ J, (a i - a j) ^ 2) + (∑ i ∈ J, a i) ^ 2 =
    J.card * ∑ i ∈ J, (a i) ^ 2 := by
  have hs : (∑ i ∈ J, ∑ j ∈ J,
      ((a i - a j) ^ 2 + (a j - a i) ^ 2 + 2 * a i * a j)) =
      ∑ i ∈ J, ∑ j ∈ J, ((a i) ^ 2 + (a j) ^ 2) := by
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      two_directions (a i) (a j)
  have ht : (∑ i ∈ J, ∑ j ∈ J, (a j - a i) ^ 2) =
      ∑ i ∈ J, ∑ j ∈ J, (a i - a j) ^ 2 := Finset.sum_comm
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, ht] at hs
  linarith only [hs]

/-- The two nonnegative corrections to the sliding window bound. -/
lemma energy (moments : H2) (M w : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 M) (hSid : IsSidon (A : Set ℕ)) :
    let J := Finset.Icc 1 (M + w)
    let a (j : ℕ) := (A.filter fun x ↦ j < x + w ∧ x ≤ j).card
    let P := (A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.2 - p.1 < w
    let U := ∑ z ∈ Finset.range w \ P.image (fun p ↦ w - (p.2 - p.1)), z
    let V := ∑ i ∈ J, ∑ j ∈ J, (a i - a j) ^ 2
    (w * A.card) ^ 2 + V + 2 * (M + w) * U + (M + w) * w =
      (M + w) * w * (A.card + w) := by
  intro J a P U V
  obtain ⟨h1, h2⟩ := moments M w A hA hSid
  have hd := dispersion J a
  have hj : J.card = M + w := by simp [J]
  change (∑ j ∈ J, a j) = w * A.card at h1
  change (∑ j ∈ J, (a j) ^ 2) + 2 * U + w = w * (A.card + w) at h2
  rw [h1, hj] at hd
  change V + (w * A.card) ^ 2 = _ at hd
  linarith only [hd, congrArg (fun z : ℕ ↦ (M + w) * z) h2]

lemma length_bound (k w M c V U : ℕ) (hm : M < 4 * k ^ 2) (hw : 0 < w)
    (he : (w * (2 * k)) ^ 2 + V + 2 * (M + w) * U + (M + w) * w =
      (M + w) * w * (2 * k + w))
    (hb : w ^ 3 + 8 * k ^ 3 * w ≤ V + 2 * (M + w) * U + c * (2 * k) * w ^ 2) :
    4 * k ^ 2 ≤ M + (c + 1) * (2 * k) := by
  apply (Nat.mul_le_mul_left_iff (pow_pos hw 2)).mp
  linarith only [he, hb, Nat.mul_le_mul_left (2 * k * w) hm.le, Nat.zero_le ((M + w) * w)]

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R1_H2_R1.H1 := by
  rintro ⟨c, hc⟩ moments
  refine ⟨c + 1, ?_⟩
  rintro M k hk hM ⟨A, hA, hs, hn, hleft, hright, hlow, hhigh, hmid⟩
  let w := k * Nat.sqrt k
  let J := Finset.Icc 1 (M + w)
  let a (j : ℕ) := (A.filter fun x ↦ j < x + w ∧ x ≤ j).card
  have hw : 0 < w := by
    have : 1 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega)
    exact Nat.mul_pos (by omega) this
  have he := energy moments M w A hA hs
  dsimp only at he
  rw [hn] at he
  apply length_bound k w M c _ _ hM hw he
  have hv : (∑ i ∈ J, ∑ j ∈ J, min ((a i - a j) ^ 2) k) ≤
      ∑ i ∈ J, ∑ j ∈ J, (a i - a j) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ min_le_left _ _
  exact (hc M k hk hM A hA hs hn hleft hright hlow hhigh hmid).trans
    (Nat.add_le_add_right (Nat.add_le_add_right hv _) _)

end OMA.R_Erdos30_erdos_30_variants_O_one_R1_H2_R1_H1_R1

