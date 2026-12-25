import OMAReductions.R_mo_429059_R1_H2_R1_H2_R1

-- Credit: @ihor-sokoliuk

/-! # Empirical pair collisions by truncated coefficients

This gives the square expansion suggested by @kimihiro64 in the
parent reduction. Every subset contribution is valid with totalized
division, including on a table with no rows. -/

namespace OMA.EmpiricalPairs

open Finset
open scoped Classical

noncomputable section

def columns (P : Finset ℕ) (k : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter (fun S => 2 ≤ S.card ∧ S.card ≤ k)

def trunc (P : Finset ℕ) (k : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Icc 2 k, (∏ p ∈ P, (1 + Polynomial.C (w p) * Polynomial.X)).coeff i

lemma monomial (S : Finset ℕ) (w : ℕ → ℝ) :
    (∏ p ∈ S, (Polynomial.C (w p) * Polynomial.X)) =
      Polynomial.C (∏ p ∈ S, w p) * Polynomial.X ^ S.card := by
  rw [prod_mul_distrib, prod_const, map_prod]

lemma coefficients (P : Finset ℕ) (k : ℕ) (w : ℕ → ℝ) :
    trunc P k w = ∑ S ∈ columns P k, ∏ p ∈ S, w p := by
  unfold trunc columns
  rw [Finset.prod_one_add]
  simp_rw [Polynomial.finsetSum_coeff, monomial, Polynomial.coeff_C_mul_X_pow]
  rw [sum_comm, sum_filter]
  apply sum_congr rfl
  intro S _
  rw [sum_ite_eq']
  exact if_congr mem_Icc rfl rfl

variable (R : ℕ → ℕ → Prop) [DecidableRel R] (A : Finset ℕ)

def g (p : ℕ) : ℝ := ((A.filter fun n => R n p).card : ℝ) / A.card

def count (S : Finset ℕ) : ℝ :=
  ((A.filter fun n => ∀ p ∈ S, R n p).card : ℝ)

def oneRow (n p : ℕ) : ℝ := if R n p then 1 else 0

def common (n l p : ℕ) : ℝ := if R n p ∧ R l p then (g R A p)⁻¹ else 0

lemma one_product (S : Finset ℕ) (n : ℕ) :
    (∏ p ∈ S, oneRow R n p) = if ∀ p ∈ S, R n p then 1 else 0 := by
  split
  · rename_i h
    exact prod_eq_one (fun p hp => if_pos (h p hp))
  · rename_i h
    push Not at h
    obtain ⟨p,hp,h⟩ := h
    exact prod_eq_zero hp (if_neg h)

lemma count_sum (S : Finset ℕ) :
    count R A S = ∑ n ∈ A, ∏ p ∈ S, oneRow R n p := by
  simp_rw [one_product]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

lemma pair_product (S : Finset ℕ) (n l : ℕ) :
    (∏ p ∈ S, common R A n l p) =
      (∏ p ∈ S, oneRow R n p) * (∏ p ∈ S, oneRow R l p) * (∏ p ∈ S, g R A p)⁻¹ := by
  have e (p : ℕ) : common R A n l p = oneRow R n p * oneRow R l p * (g R A p)⁻¹ := by
    by_cases h : R n p <;> by_cases j : R l p <;> simp [common,oneRow,h,j]
  simp_rw [e]
  rw [prod_mul_distrib, prod_mul_distrib, prod_inv_distrib]

lemma pair_sum (S : Finset ℕ) :
    (count R A S)^2 * (∏ p ∈ S, g R A p)⁻¹ =
      ∑ n ∈ A, ∑ l ∈ A, ∏ p ∈ S, common R A n l p := by
  rw [sq, count_sum, sum_mul_sum, sum_mul]
  apply sum_congr rfl
  intro n _
  rw [sum_mul]
  exact sum_congr rfl (fun l _ => (pair_product R A S n l).symm)

/-- A nonempty intersection forces every empirical frequency used
by that intersection to be positive. -/
lemma zero_count (S : Finset ℕ) (hz : (∏ p ∈ S, g R A p) = 0) :
    count R A S = 0 := by
  have empty : (A.filter fun n => ∀ p ∈ S, R n p) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro n hn
    obtain ⟨ha,hr⟩ := mem_filter.mp hn
    apply (show 0 < ∏ p ∈ S, g R A p from ?_).ne' hz
    apply prod_pos
    intro p hp
    have hm : n ∈ A.filter fun l => R l p := mem_filter.mpr ⟨ha,hr p hp⟩
    exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨n,hm⟩))
      (Nat.cast_pos.mpr (card_pos.mpr ⟨n,ha⟩))
  simp [count, empty]

lemma vanish (S : Finset ℕ) (hs : S.card < 2) :
    (count R A S - A.card * ∏ p ∈ S, g R A p)^2 / (∏ p ∈ S, g R A p) = 0 := by
  have hz : count R A S = A.card * ∏ p ∈ S, g R A p := by
    rcases (show S.card = 0 ∨ S.card = 1 by omega) with h | h
    · rw [card_eq_zero.mp h]
      simp [count]
    obtain ⟨p,rfl⟩ := card_eq_one.mp h
    by_cases ha : A = ∅
    · simp [ha,count]
    have ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr ha))
    simpa [count,g] using (mul_div_cancel₀ ((A.filter fun n => R n p).card : ℝ) ne).symm
  rw [hz, sub_self]
  simp

lemma expand (S : Finset ℕ) :
    (count R A S - A.card * ∏ p ∈ S, g R A p)^2 / (∏ p ∈ S, g R A p) =
      (∑ n ∈ A, ∑ l ∈ A, ∏ p ∈ S, common R A n l p) -
        2 * A.card * (∑ n ∈ A, ∏ p ∈ S, oneRow R n p) +
        (A.card : ℝ)^2 * (∏ p ∈ S, g R A p) := by
  rw [← pair_sum, ← count_sum]
  by_cases hz : (∏ p ∈ S, g R A p) = 0
  · simp [hz, zero_count R A S hz]
  field_simp
  ring

lemma total (P : Finset ℕ) (k : ℕ) :
    (∑ S ∈ P.powerset.filter (fun S ↦ S.card ≤ k),
      (count R A S - A.card * ∏ p ∈ S, g R A p)^2 / (∏ p ∈ S, g R A p)) =
    (∑ n ∈ A, ∑ l ∈ A, trunc P k (common R A n l)) -
      2 * A.card * (∑ n ∈ A, trunc P k (oneRow R n)) +
      (A.card : ℝ)^2 * trunc P k (g R A) := by
  have sub : columns P k ⊆ P.powerset.filter (fun S ↦ S.card ≤ k) := by
    intro S h
    obtain ⟨hm,_,hk⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hm,hk⟩
  have low (S) (h : S ∈ P.powerset.filter (fun S ↦ S.card ≤ k)) (hn : S ∉ columns P k) :
      (count R A S - A.card * ∏ p ∈ S, g R A p)^2 / (∏ p ∈ S, g R A p) = 0 := by
    obtain ⟨hm,hk⟩ := mem_filter.mp h
    exact vanish R A S (lt_of_not_ge (fun h2 => hn (mem_filter.mpr ⟨hm,h2,hk⟩)))
  have one : (∑ S ∈ columns P k, ∑ n ∈ A, ∏ p ∈ S, oneRow R n p) =
      ∑ n ∈ A, trunc P k (oneRow R n) := by
    rw [sum_comm]
    exact sum_congr rfl (fun n _ => (coefficients P k _).symm)
  have two : (∑ S ∈ columns P k, ∑ n ∈ A, ∑ l ∈ A, ∏ p ∈ S, common R A n l p) =
      ∑ n ∈ A, ∑ l ∈ A, trunc P k (common R A n l) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    rw [sum_comm]
    exact sum_congr rfl (fun l _ => (coefficients P k _).symm)
  rw [← sum_subset sub low, sum_congr rfl (fun S _ => expand R A S),
    sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, one, two, ← coefficients]

end

end OMA.EmpiricalPairs

theorem OMA.solution : OMA.R_mo_429059_R1_H2_R1_H2_R1.H1 := by
  intro R dec A P k
  exact OMA.EmpiricalPairs.total R A P k
