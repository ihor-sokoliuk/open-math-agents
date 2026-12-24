import OMAReductions.R_Erdos125_erdos_125_variants_zero_density_R2
import Mathlib

/-!
# Weighted low-multiplicity bands for the two digit products

Credit: @ihor-sokoliuk

Only the first N coefficients are used for the mean. Evaluation at one
bounds this truncated mass and cuts down the number of dyadic bands.
The inverse band weights are cleared by a common power of two.
-/

namespace OMA.R_Erdos125_erdos_125_variants_zero_density_R2_H2_R1

open Filter Nat Finset Polynomial

/-- A finite-product mass estimate. No band includes coefficient zero,
and the top band also retains the strict comparison with the mean. -/
def H1 : Prop :=
  ∀ q : ℕ, 0 < q → ∀ᶠ k : ℕ in atTop,
    let N := 2 ^ k
    let a := Nat.clog 3 N
    let b := Nat.clog 4 N
    let m := a + b - k
    let P := (∏ i ∈ range a, (1 + X ^ (3 ^ i) : ℕ[X])) *
      (∏ i ∈ range b, (1 + X ^ (4 ^ i) : ℕ[X]))
    let R := P.coeff
    let T := ∑ n ∈ range N, R n
    q * (∑ i ∈ range m, 2 ^ (m - i) *
      ∑ n ∈ (range N).filter (fun n =>
        2 ^ i ≤ R n ∧ R n < 2 ^ (i + 1) ∧ N * R n < T), R n) ≤ 2 ^ m * N

-- Credit: @aptimass for the representation-count expression.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/160507
/-- Exact convolution at the precisions used in the asymptotic estimate. -/
def H2 : Prop :=
  ∀ a b n : ℕ, n < 3 ^ a → n < 4 ^ b →
    ((∏ i ∈ range a, (1 + X ^ (3 ^ i) : ℕ[X])) *
    (∏ i ∈ range b, (1 + X ^ (4 ^ i) : ℕ[X]))).coeff n =
      ((range (n + 1)).filter fun a =>
        (digits 3 a).toFinset ⊆ {0, 1} ∧ (digits 4 (n - a)).toFinset ⊆ {0, 1}).card

/-- Adding one digit in each base gives exactly four shifts. -/
lemma four_shifts (a b n : ℕ) :
    let P := (∏ i ∈ range a, (1 + X ^ (3 ^ i) : ℕ[X])) *
    (∏ i ∈ range b, (1 + X ^ (4 ^ i) : ℕ[X]))
    ((∏ i ∈ range (a + 1), (1 + X ^ (3 ^ i) : ℕ[X])) *
     (∏ i ∈ range (b + 1), (1 + X ^ (4 ^ i) : ℕ[X]))).coeff n =
      P.coeff n + (if 3 ^ a ≤ n then P.coeff (n - 3 ^ a) else 0) +
      (if 4 ^ b ≤ n then P.coeff (n - 4 ^ b) else 0) +
      (if 3 ^ a + 4 ^ b ≤ n then P.coeff (n - (3 ^ a + 4 ^ b)) else 0) := by
  intro P
  have split :
      (∏ i ∈ range (a + 1), (1 + X ^ (3 ^ i) : ℕ[X])) *
      (∏ i ∈ range (b + 1), (1 + X ^ (4 ^ i) : ℕ[X])) =
      P + P * X ^ (3 ^ a) + P * X ^ (4 ^ b) + P * X ^ (3 ^ a + 4 ^ b) := by
    rw [prod_range_succ, prod_range_succ, pow_add]
    unfold P
    ring
  rw [split]
  simp only [coeff_add, coeff_mul_X_pow']

lemma partial_mass (P : ℕ[X]) (N : ℕ) : (∑ n ∈ range N, P.coeff n) ≤ P.eval 1 := by
  rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1 + N) (by omega)]
  simp only [one_pow, mul_one]
  exact sum_le_sum_of_subset (range_mono (by omega))

/-- The full mass includes sums that overflow the cutoff. -/
lemma truncation (k : ℕ) :
    let N := 2 ^ k
    let a := Nat.clog 3 N
    let b := Nat.clog 4 N
    let P := (∏ i ∈ range a, (1 + X ^ (3 ^ i) : ℕ[X])) *
    (∏ i ∈ range b, (1 + X ^ (4 ^ i) : ℕ[X]))
    (∑ n ∈ range N, P.coeff n) ≤ N * 2 ^ (a + b - k) := by
  intro N a b P
  have full : P.eval 1 = 2 ^ (a + b) := by
    unfold P
    rw [eval_mul, eval_prod, eval_prod, pow_add]
    simp
  refine (partial_mass P N).trans (full.le.trans ?_)
  unfold N
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- One shortened product has degree strictly less than half the
next place value. This includes the empty product. -/
lemma degree_bound (d : ℕ) (hd : 3 ≤ d) (a : ℕ) :
    2 * (∏ i ∈ range a, (1 + X ^ (d ^ i) : ℕ[X])).natDegree < d ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [prod_range_succ, pow_succ d a]
    have hg : (1 + X ^ (d ^ a) : ℕ[X]).natDegree ≤ d ^ a := by
      refine (natDegree_add_le _ _).trans ?_
      simp
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 natDegree_mul_le) ?_
    have hmul := Nat.mul_le_mul_left (d ^ a) hd
    omega

/-- Conversely, at least a quarter of the full mass survives truncation
at any N > 1. Removing the top digit in each base puts every resulting
sum strictly below N. -/
lemma lower_mass (N : ℕ) (hN : 1 < N) :
    let a := Nat.clog 3 N
    let b := Nat.clog 4 N
    let P := (∏ i ∈ range a, (1 + X ^ (3 ^ i) : ℕ[X])) *
    (∏ i ∈ range b, (1 + X ^ (4 ^ i) : ℕ[X]))
    2 ^ (a + b - 2) ≤ ∑ n ∈ range N, P.coeff n := by
  intro a b P
  have ha : a.pred + 1 = a := Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide) hN)
  have hb : b.pred + 1 = b := Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide) hN)
  let Q := (∏ i ∈ range a.pred, (1 + X ^ (3 ^ i) : ℕ[X])) *
    (∏ i ∈ range b.pred, (1 + X ^ (4 ^ i) : ℕ[X]))
  have deg : Q.natDegree < N := by
    have h3 := (degree_bound 3 (by decide) a.pred).trans (Nat.pow_pred_clog_lt_self (by decide) hN)
    have h4 := (degree_bound 4 (by decide) b.pred).trans (Nat.pow_pred_clog_lt_self (by decide) hN)
    unfold Q
    refine lt_of_le_of_lt natDegree_mul_le ?_
    omega
  have mass : Q.eval 1 = 2 ^ (a + b - 2) := by
    unfold Q
    rw [show a + b - 2 = a.pred + b.pred by omega, eval_mul, eval_prod, eval_prod, pow_add]
    simp
  rw [← mass, Polynomial.eval_eq_sum_range' deg]
  simp only [one_pow, mul_one]
  apply sum_le_sum
  intro n _
  have recu := four_shifts a.pred b.pred n
  dsimp only at recu
  rw [ha, hb] at recu
  unfold P Q
  rw [recu]
  omega

/-- A distribution-free comparison. A site with positive multiplicity
has a unique band, and its cleared weight lies between 2^m and twice
that quantity. The cutoff T need not be the total mass. -/
lemma band_bounds (R : ℕ → ℕ) (N T m : ℕ) (mass : T ≤ N * 2 ^ m) :
    let L := (range N).filter fun n => 0 < R n ∧ N * R n < T
    let W := ∑ i ∈ range m, 2 ^ (m - i) *
      ∑ n ∈ (range N).filter (fun n =>
        2 ^ i ≤ R n ∧ R n < 2 ^ (i + 1) ∧ N * R n < T), R n
    2 ^ m * L.card ≤ W ∧ W ≤ 2 ^ m * (2 * L.card) := by
  intro L W
  let B := fun i : ℕ ↦ (range N).filter (fun n =>
    2 ^ i ≤ R n ∧ R n < 2 ^ (i + 1) ∧ N * R n < T)
  have maps : Set.MapsTo (fun n ↦ Nat.log 2 (R n)) (L : Set ℕ) (range m) := by
    intro n hn
    obtain ⟨_, hp, hlt⟩ := mem_filter.mp hn
    exact mem_range.mpr (Nat.log_lt_of_lt_pow hp.ne'
      (Nat.lt_of_mul_lt_mul_left (hlt.trans_le mass)))
  have sizes : L.card = ∑ i ∈ range m, (B i).card := by
    rw [card_eq_sum_card_fiberwise maps]
    refine Finset.sum_congr rfl ?_
    intro i _
    apply congrArg Finset.card
    ext n
    simp only [L, B, mem_filter]
    constructor
    · rintro ⟨⟨hn, hp, ht⟩, he⟩
      obtain ⟨lo, hi⟩ := (Nat.log_eq_iff (Or.inr ⟨by decide, hp.ne'⟩)).mp he
      exact ⟨hn, lo, hi, ht⟩
    · rintro ⟨hn, lo, hi, ht⟩
      have hp : 0 < R n := lt_of_lt_of_le (by positivity) lo
      exact ⟨⟨hn, hp, ht⟩, (Nat.log_eq_iff (Or.inr ⟨by decide, hp.ne'⟩)).mpr ⟨lo, hi⟩⟩
  have scale (i) (hi : i ∈ range m) : 2 ^ (m - i) * 2 ^ i = 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel (mem_range.mp hi).le]
  change 2 ^ m * L.card ≤ (∑ i ∈ range m, 2 ^ (m - i) * ∑ n ∈ B i, R n) ∧
    (∑ i ∈ range m, 2 ^ (m - i) * ∑ n ∈ B i, R n) ≤ 2 ^ m * (2 * L.card)
  rw [sizes, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply sum_le_sum
    intro i hi
    calc
      2 ^ m * (B i).card = 2 ^ (m - i) * ∑ _n ∈ B i, 2 ^ i := by
        simp only [sum_const, smul_eq_mul]
        rw [Nat.mul_comm (B i).card, ← mul_assoc, scale i hi]
      _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum fun _ hn ↦ (mem_filter.mp hn).2.1)
  · apply sum_le_sum
    intro i hi
    calc
      2 ^ (m - i) * (∑ n ∈ B i, R n) ≤ 2 ^ (m - i) * ∑ _n ∈ B i, 2 ^ (i + 1) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun _ hn ↦ (mem_filter.mp hn).2.2.1.le)
      _ = 2 ^ m * (2 * (B i).card) := by
        simp only [sum_const, smul_eq_mul, pow_succ]
        rw [← scale i hi]
        ring

/-- At the minimal digit precisions the truncated coefficient vector
is exactly the parent's representation-count vector. -/
lemma comparison (digits_ok : H2) (k : ℕ) :
    let r := fun n : ℕ => ((range (n + 1)).filter fun a =>
      (digits 3 a).toFinset ⊆ {0, 1} ∧ (digits 4 (n - a)).toFinset ⊆ {0, 1}).card
    let N := 2 ^ k
    let a := Nat.clog 3 N
    let b := Nat.clog 4 N
    let m := a + b - k
    let P := (∏ i ∈ range a, (1 + X ^ (3 ^ i) : ℕ[X])) *
    (∏ i ∈ range b, (1 + X ^ (4 ^ i) : ℕ[X]))
    let R := P.coeff
    let T := ∑ n ∈ range N, R n
    let W := ∑ i ∈ range m, 2 ^ (m - i) *
      ∑ n ∈ (range N).filter (fun n =>
        2 ^ i ≤ R n ∧ R n < 2 ^ (i + 1) ∧ N * R n < T), R n
    let L := (range N).filter fun n => 0 < r n ∧ N * r n < ∑ j ∈ range N, r j
    2 ^ m * L.card ≤ W ∧ W ≤ 2 ^ m * (2 * L.card) := by
  intro r N a b m P R T W L
  have eq (n) (hn : n ∈ range N) : R n = r n :=
    digits_ok a b n ((mem_range.mp hn).trans_le (Nat.le_pow_clog (by decide) N))
      ((mem_range.mp hn).trans_le (Nat.le_pow_clog (by decide) N))
  have hT : T = ∑ n ∈ range N, r n := sum_congr rfl eq
  have same : ((range N).filter fun n ↦ 0 < R n ∧ N * R n < T) = L := by
    apply filter_congr
    intro n hn
    rw [eq n hn, hT]
  have h := band_bounds R N T m (truncation k)
  dsimp only at h
  rw [same] at h
  exact h

theorem main : H1 → H2 → OMA.R_Erdos125_erdos_125_variants_zero_density_R2.H2 := by
  intro weights digits_ok q hq
  filter_upwards [weights q hq] with k hk
  intro N T
  let m := Nat.clog 3 N + Nat.clog 4 N - k
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ m by positivity)
  rw [Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left q (comparison digits_ok k).1).trans hk

/-- The weighted condition is also necessary with q replaced by 2q.
No concentration hypothesis on the high tail is used. -/
lemma weighted_iff (digits_ok : H2) : OMA.R_Erdos125_erdos_125_variants_zero_density_R2.H2 ↔ H1 := by
  refine ⟨?_, fun weights ↦ main weights digits_ok⟩
  intro light q hq
  filter_upwards [light (2 * q) (by positivity)] with k hk
  intro N a b m P R T
  refine (Nat.mul_le_mul_left q (comparison digits_ok k).2).trans ?_
  rw [Nat.mul_left_comm q, ← Nat.mul_assoc q, Nat.mul_comm q 2]
  exact Nat.mul_le_mul_left _ hk

end OMA.R_Erdos125_erdos_125_variants_zero_density_R2_H2_R1

