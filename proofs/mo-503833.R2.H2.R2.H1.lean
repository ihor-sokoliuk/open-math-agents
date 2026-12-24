import OMAReductions.R_mo_503833_R2_H2_R2

-- Credit: @ihor-sokoliuk

/-! # Degree, leading term and parity of the unreduced iterates -/

open Polynomial OMA.S_mo_503833

namespace OMA.Iter503833

lemma iter_succ (n : ℕ) :
    iter (n+1) = ((iter n).1^2 - (iter n).2^2, (iter n).1 * (iter n).2) := by
  simp only [iter, Function.iterate_succ_apply']

lemma g_succ (n : ℕ) : g (n+1) = (iter n).1 * g n - (iter n).2^2 := by
  unfold g
  rw [iter_succ]
  dsimp only
  ring

lemma pair_data (n : ℕ) :
    (iter n).1.Monic ∧ (iter n).2.Monic ∧
    (iter n).1.natDegree = 2^n ∧ (iter n).2.natDegree + 1 = 2^n := by
  induction n with
  | zero => simp [iter, monic_X]
  | succ n ih =>
    obtain ⟨hn, hd, a, b⟩ := ih
    have lt : ((iter n).2^2).natDegree < ((iter n).1^2).natDegree := by
      rw [natDegree_pow, natDegree_pow]
      omega
    rw [iter_succ, pow_succ (2 : ℕ) n]
    refine ⟨(hn.pow 2).sub_of_left (degree_lt_degree lt), hn.mul hd, ?_, ?_⟩
    · simp only [natDegree_sub_eq_left_of_natDegree_lt lt, natDegree_pow]
      omega
    · simp only [natDegree_mul hn.ne_zero hd.ne_zero]
      omega

/-- At equal degrees the top coefficient of the difference survives
precisely when the two leading coefficients differ. -/
lemma tie (a b : ℚ[X]) (h : a.natDegree = b.natDegree)
    (hne : a.leadingCoeff ≠ b.leadingCoeff) :
    (a-b).natDegree = a.natDegree ∧ (a-b).leadingCoeff = a.leadingCoeff - b.leadingCoeff := by
  have hc : (a-b).coeff a.natDegree = a.leadingCoeff - b.leadingCoeff := by
    rw [coeff_sub, show b.coeff a.natDegree = b.leadingCoeff by rw [h]; rfl]
    rfl
  have he := natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_sub_le a b).trans (by omega : max a.natDegree b.natDegree ≤ a.natDegree))
    (hc.trans_ne (sub_ne_zero.mpr hne))
  exact ⟨he, by rw [Polynomial.leadingCoeff, he]; exact hc⟩

lemma degree_info (n : ℕ) (hn : 1 ≤ n) :
    (g n).natDegree + 2 = 2^n ∧ (g n).leadingCoeff = -(n : ℚ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have one : g 1 = -1 := by
      rw [g_succ 0]
      simp [g, iter]
    simp [one]
  | succ n hn ih =>
    obtain ⟨mn, md, a, b⟩ := pair_data n
    have ng : g n ≠ 0 := by
      intro e
      have hz := ih.2
      rw [e, leadingCoeff_zero] at hz
      have hpos : (0 : ℚ) < n := Nat.cast_pos.mpr (by omega)
      linarith
    have hdeg : ((iter n).1 * g n).natDegree = ((iter n).2^2).natDegree := by
      rw [natDegree_mul mn.ne_zero ng, natDegree_pow]
      omega
    have hlc : ((iter n).1 * g n).leadingCoeff ≠ ((iter n).2^2).leadingCoeff := by
      rw [leadingCoeff_mul, mn.leadingCoeff, ih.2, (md.pow 2).leadingCoeff, one_mul]
      have : (0 : ℚ) ≤ n := Nat.cast_nonneg _
      linarith
    obtain ⟨he, hl⟩ := tie _ _ hdeg hlc
    rw [g_succ, he, hl, pow_succ, natDegree_mul mn.ne_zero ng, leadingCoeff_mul,
      mn.leadingCoeff, ih.2, (md.pow 2).leadingCoeff, Nat.cast_succ]
    constructor
    · omega
    · ring

lemma parity_info (n : ℕ) (hn : 1 ≤ n) :
    (iter n).1.comp (-X) = (iter n).1 ∧ (iter n).2.comp (-X) = -(iter n).2 ∧
    ((iter n).1.eval 0)^2 = 1 ∧ (iter n).2.eval 0 = 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [iter_succ 0]
    simp [iter, sub_comp, pow_comp]
  | succ n _ ih =>
    obtain ⟨a, b, c, d⟩ := ih
    rw [iter_succ]
    simp [sub_comp, mul_comp, pow_comp, a, b, c, d]

lemma constant_info (n : ℕ) (hn : 2 ≤ n) : (g n).coeff 0 = 1 := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨_, _, a, b⟩ := parity_info n (by omega)
    simp [g, iter_succ, coeff_zero_eq_eval_zero, a, b]

end OMA.Iter503833

open OMA.Iter503833

theorem OMA.solution : OMA.R_mo_503833_R2_H2_R2.H1 := by
  intro n hn
  obtain ⟨a, b, _, _⟩ := parity_info n (by omega)
  obtain ⟨c, d⟩ := degree_info n (by omega)
  exact ⟨by simp [g, sub_comp, mul_comp, a, b], by omega, d, constant_info n hn⟩
