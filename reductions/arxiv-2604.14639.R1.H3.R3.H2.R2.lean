import OMAReductions.R_arxiv_2604_14639_R1_H3_R3
import Mathlib

/-!
# A finite exponent range for the strict interior mode

Cross multiplication produces finite families of natural bases. Each
family has sum at most (a + 1)^(2m - 1). Comparisons stabilize from
that exponent on, including ties. The only open test uses natural
arithmetic and a finite range of exponents for each pair m,a.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_arxiv_2604_14639_R1_H3_R3_H2_R2

open OMA.S_arxiv_2604_14639 Finset

/-- A finite test for each positive integral a and each m at least four. -/
def H1 : Prop :=
  ∀ a m : ℕ, 0 < a → 4 ≤ m → ∀ l : ℕ, 0 < l → l ≤ (a + 1) ^ (2*m - 1) →
  ∃ r : ℕ, 0 < r ∧ r < m ∧
    (∀ s : ℕ, 0 < s → s < m → s ≠ r →
      (∑ z ∈ range (s + 1) ×ˢ range (r + 1),
        ((m.choose z.1 * a ^ z.1) * (r.choose z.2 * a ^ z.2)) ^ l) <
      ∑ z ∈ range (r + 1) ×ˢ range (s + 1),
        ((m.choose z.1 * a ^ z.1) * (s.choose z.2 * a ^ z.2)) ^ l) ∧
    (a*m+a+2)/(2*a+1) ≤ r+1 ∧ r ≤ (a*m+a+2)/(2*a+1)+1

/-- Multiplicities are retained by indexing each occurrence separately.
The threshold depends only on a bound for the sum of the bases. -/
def H2 : Prop :=
  ∀ (α β : Type) (S : Finset α) (T : Finset β) (f : α → ℕ) (g : β → ℕ) (B l : ℕ),
    0 < B → B ≤ l → (∑ i ∈ S, f i) ≤ B → (∑ i ∈ T, g i) ≤ B →
    (((∑ i ∈ S, f i ^ l) < ∑ i ∈ T, g i ^ l) ↔
    ((∑ i ∈ S, f i ^ B) < ∑ i ∈ T, g i ^ B))

theorem binomial_row (r a : ℕ) :
    (∑ i ∈ range (r + 1), r.choose i * a ^ i) = (a + 1)^r := by
  rw [add_pow]
  exact sum_congr rfl fun i _ => by simp only [one_pow, mul_one, Nat.cast_id, mul_comm]

theorem mass (m a s r : ℕ) (hs : s < m) (hr : r < m) :
    (∑ z ∈ range (s + 1) ×ˢ range (r + 1),
      (m.choose z.1 * a ^ z.1) * (r.choose z.2 * a ^ z.2)) ≤ (a + 1) ^ (2*m - 1) := by
  have le : (∑ i ∈ range (s + 1), m.choose i * a ^ i) ≤ (a + 1)^m := by
    rw [← binomial_row]
    exact sum_le_sum_of_subset (range_mono (by omega))
  rw [sum_product]
  simp only
  rw [← sum_mul_sum, binomial_row]
  exact (Nat.mul_le_mul_right _ le).trans (by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega))

theorem cross (m l a s r : ℕ) :
    x m l a s < x m l a r ↔
    (∑ z ∈ range (s + 1) ×ˢ range (r + 1),
      ((m.choose z.1 * a ^ z.1) * (r.choose z.2 * a ^ z.2)) ^ l) <
    ∑ z ∈ range (r + 1) ×ˢ range (s + 1),
      ((m.choose z.1 * a ^ z.1) * (s.choose z.2 * a ^ z.2)) ^ l := by
  have den (j : ℕ) : 0 < ∑ i ∈ range (j + 1), ((j.choose i : ℝ) * (a : ℝ) ^ i) ^ l := by
    apply sum_pos'
    · intro i _
      positivity
    · exact ⟨0, by simp, by simp⟩
  unfold x
  rw [div_lt_div_iff₀ (den s) (den r), sum_mul_sum, sum_mul_sum, sum_product, sum_product]
  simp only [mul_pow]
  norm_cast

theorem stabilize (h : H2) (m l a s r : ℕ) (hs : s < m) (hr : r < m)
    (big : (a + 1) ^ (2*m - 1) ≤ l) :
    x m l a s < x m l a r ↔
      x m ((a + 1) ^ (2*m - 1)) a s < x m ((a + 1) ^ (2*m - 1)) a r := by
  rw [cross, cross]
  exact h _ _ _ _ (fun z : ℕ × ℕ => (m.choose z.1 * a ^ z.1) * (r.choose z.2 * a ^ z.2))
    (fun z : ℕ × ℕ => (m.choose z.1 * a ^ z.1) * (s.choose z.2 * a ^ z.2))
    _ _ (by positivity) big (mass m a s r hs hr) (mass m a r s hr hs)

theorem necessary (h : OMA.R_arxiv_2604_14639_R1_H3_R3.H2) : H1 := by
  intro a m ha hm l hl _
  obtain ⟨r, pos, small, mode, lo, hi⟩ := h l a m hl ha hm
  exact ⟨r, pos, small, fun s hs ht ne => (cross _ _ _ _ _).mp (mode s hs ht ne), lo, hi⟩

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R3.H2 := by
  intro test stable l a m hl ha hm
  let B := (a + 1) ^ (2*m - 1)
  obtain ⟨r, pos, small, mode, lo, hi⟩ := test a m ha hm (min l B)
    (lt_min hl (show 0 < B by unfold B; positivity)) (min_le_right _ _)
  refine ⟨r, pos, small, ?_, lo, hi⟩
  intro s hs ht ne
  have v := (cross m (min l B) a s r).mpr (mode s hs ht ne)
  rcases le_total l B with h | h
  · rwa [min_eq_left h] at v
  · rw [min_eq_right h] at v
    exact (stabilize stable m l a s r ht small h).mpr v

end OMA.R_arxiv_2604_14639_R1_H3_R3_H2_R2

