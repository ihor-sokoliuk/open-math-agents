import OMAReductions.R_OeisA38771_conjecture2_R1_H2_R1_H1_R1
import Mathlib

-- Step OeisA38771.conjecture2.R1.H2.R1.H1.R1.H1
-- Credit: @ihor-sokoliuk

/-!
An elementary global bound for the logarithm of the primorial.
The classical Chebyshev factorial ratio with divisors 2, 3, 5, 30
covers every prime in (m/6,m]. The two larger binomial coefficients
are bounded by powers of two. A lower bound for the third one and
the floor discrepancy pay for the rounding at integer arguments.
-/

namespace PrimorialEstimate

open Finset

private lemma balance (m : ℕ) :
    m/2 + m/3 + m/5 ≤ m + m/30 ∧ m + m/30 ≤ m/2 + m/3 + m/5 + 1 := by
  have table : ∀ r : Fin 30, r.val/2 + r.val/3 + r.val/5 ≤ r.val ∧
      r.val ≤ r.val/2 + r.val/3 + r.val/5 + 1 := by decide
  obtain ⟨h1,h2⟩ := table ⟨m%30, Nat.mod_lt _ (by decide)⟩
  dsimp only at h1 h2
  omega

private lemma prime_exp (m : ℕ) {q : ℕ} (hq : q.Prime) :
    (primorial m).factorization q = if q ≤ m then 1 else 0 := by
  split
  · rename_i h
    exact Nat.factorization_eq_one_of_squarefree (squarefree_primorial m) hq
      (hq.dvd_primorial_iff.mpr h)
  · rename_i h
    exact Nat.factorization_eq_zero_of_not_dvd (mt hq.dvd_primorial_iff.mp h)

private lemma floor_swap (m a b : ℕ) : m/a/b = m/b/a := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]

private lemma local_exponent (m i : ℕ) {q : ℕ} (hq : q.Prime) :
    (if i=1 then (primorial m).factorization q else 0) +
        (m/2/q^i + m/3/q^i + m/5/q^i) ≤
      (if i=1 then (primorial (m/6)).factorization q else 0) +
        (m/q^i + m/30/q^i) := by
  rw [floor_swap m 2, floor_swap m 3, floor_swap m 5, floor_swap m 30]
  by_cases hi : i=1
  · subst i
    rw [if_pos rfl, if_pos rfl, prime_exp m hq, prime_exp (m/6) hq, pow_one]
    have h := (balance (m/q)).1
    by_cases ht : m/6 < q ∧ q ≤ m
    · have hlo : 1 ≤ m/q := (Nat.le_div_iff_mul_le hq.pos).mpr (by simpa using ht.2)
      have hhi : m/q < 6 := (Nat.div_lt_iff_lt_mul hq.pos).mpr (by omega)
      split_ifs <;> omega
    · split_ifs <;> omega
  · simpa [hi] using (balance (m/q^i)).1

lemma ratio_divisibility (m : ℕ) :
    primorial m * ((m/2).factorial * (m/3).factorial * (m/5).factorial) ∣
      primorial (m/6) * (m.factorial * (m/30).factorial) := by
  have ha := primorial_ne_zero m
  have hb := primorial_ne_zero (m/6)
  apply (Nat.factorization_le_iff_dvd
    (mul_ne_zero ha (mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _)))
    (mul_ne_zero hb (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)))).mp
  intro q
  by_cases hq : q.Prime
  · have leg (u : ℕ) (hu : u ≤ m) :
        u.factorial.factorization q = ∑ i ∈ Finset.Ico 1 (m+2), u/q^i :=
      Nat.factorization_factorial hq (by have := Nat.log_le_self q u; omega)
    have h := Finset.sum_le_sum (s:=Finset.Ico 1 (m+2)) (fun i _ => local_exponent m i hq)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_Ico,
      le_refl, true_and, if_pos (by omega : 1 < m+2)] at h
    rw [Nat.factorization_mul ha (by positivity), Nat.factorization_mul hb (by positivity),
      Nat.factorization_mul (Nat.factorial_ne_zero m) (by positivity),
      Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero (m/5)),
      Nat.factorization_mul (Nat.factorial_ne_zero (m/2)) (Nat.factorial_ne_zero (m/3))]
    simp only [Finsupp.add_apply, leg (m/2) (by omega), leg (m/3) (by omega),
      leg (m/5) (by omega), leg m le_rfl, leg (m/30) (by omega)]
    exact h
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
    exact Nat.zero_le _
private lemma six_lower (c d : ℕ) (h : 6*d ≤ c) :
    (c-d).factorial * d.factorial * 6^d ≤ c.factorial := by
  induction d generalizing c with
  | zero => simp
  | succ d ih =>
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
    have hi := ih c (by omega)
    rw [Nat.succ_sub_succ_eq_sub, Nat.factorial_succ d, pow_succ, Nat.factorial_succ c]
    calc
      _ = (6*(d+1)) * ((c-d).factorial * d.factorial * 6^d) := by ring
      _ ≤ _ := Nat.mul_le_mul h hi

private lemma ratio_bound (m : ℕ) (hm : 1 ≤ m) :
    m.factorial * (m/30).factorial * 6^(m/30) ≤
      2^(m+(m-m/2)) * m * ((m/2).factorial * (m/3).factorial * (m/5).factorial) := by
  let a := m/2
  let b := m/3
  let c := m/5
  let d := m/30
  let r := m-a-b
  have ha : a ≤ m := by unfold a; omega
  have hb : b ≤ m-a := by unfold a b; omega
  have hR : r.factorial ≤ m * (c-d).factorial := by
    have hr : r ≤ c-d+1 := by
      have := (balance m).2
      unfold r a b c d
      omega
    calc
      _ ≤ (c-d+1).factorial := Nat.factorial_le hr
      _ = (c-d+1) * (c-d).factorial := Nat.factorial_succ _
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold c d; omega)
  have htail : r.factorial * d.factorial * 6^d ≤ m * c.factorial := by
    calc
      _ ≤ m * (c-d).factorial * d.factorial * 6^d := by gcongr
      _ = m * ((c-d).factorial * d.factorial * 6^d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (six_lower c d (by unfold c d; omega))
  have hbin : m.choose a * (m-a).choose b ≤ 2^(m+(m-a)) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _)
  have hid : m.factorial =
      m.choose a * (m-a).choose b * (a.factorial*b.factorial) * r.factorial := by
    conv_lhs => rw [← Nat.choose_mul_factorial_mul_factorial ha,
      ← Nat.choose_mul_factorial_mul_factorial hb]
    unfold r
    ring
  calc
    _ = (m.choose a * (m-a).choose b) * (a.factorial*b.factorial) *
        (r.factorial*d.factorial*6^d) := by rw [hid]; unfold d; ring
    _ ≤ 2^(m+(m-a)) * (a.factorial*b.factorial) * (m*c.factorial) := by gcongr
    _ = _ := by unfold a b c; ring

lemma elementary_bound (m : ℕ) (hm : 1 ≤ m) :
    primorial m * 6^(m/30) ≤ 2^(2*(m/6) + (m+(m-m/2))) * m := by
  let B := (m/2).factorial * (m/3).factorial * (m/5).factorial
  have hB : 0 < B := by unfold B; positivity
  have hdiv := Nat.le_of_dvd (show 0 < primorial (m/6) * (m.factorial * (m/30).factorial)
    from mul_pos (primorial_pos _) (by positivity)) (ratio_divisibility m)
  apply Nat.le_of_mul_le_mul_right _ hB
  calc
    _ = primorial m * B * 6^(m/30) := by ring
    _ ≤ primorial (m/6) * (m.factorial * (m/30).factorial) * 6^(m/30) :=
      Nat.mul_le_mul_right _ hdiv
    _ = primorial (m/6) * (m.factorial * (m/30).factorial * 6^(m/30)) := by ring
    _ ≤ 4^(m/6) * (2^(m+(m-m/2)) * m * B) :=
      Nat.mul_le_mul (primorial_le_four_pow _) (ratio_bound m hm)
    _ = _ := by rw [pow_add (2:ℕ) (2*(m/6)), pow_mul]; ring
private lemma log_cost (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m:ℝ) ≤ (m:ℝ)/128 - 1 + 7*Real.log 2 := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have h := Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)/2^7 by positivity)
  rw [Real.log_div hm'.ne' (by positivity), Real.log_pow] at h
  push_cast at h
  linarith

private lemma lower_six : 5*Real.log 2 ≤ 2*Real.log 6 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<2^5) (show (2:ℝ)^5 ≤ 6^2 by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  exact h

lemma primorial_log (m : ℕ) (hm : 220 ≤ m) :
    4 * Real.log (primorial m : ℝ) ≤ 5 * (m:ℝ) := by
  let A := 2*(m/6)+(m+(m-m/2))
  let d := m/30
  have hi : 4*A ≤ 7*m + 12 + 10*d := by unfold A d; omega
  have hp : 0 < (primorial m : ℝ) := by exact_mod_cast primorial_pos m
  have hm1 : 1 ≤ m := by omega
  have hu : (primorial m:ℝ) * 6^d ≤ 2^A * (m:ℝ) := by
    exact_mod_cast elementary_bound m hm1
  have hl := Real.log_le_log (by positivity) hu
  rw [Real.log_mul hp.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hl
  have hf : 4*(A:ℝ) ≤ 7*(m:ℝ) + 12 + 10*(d:ℝ) := by exact_mod_cast hi
  have hlog := mul_le_mul_of_nonneg_right hf (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hsix := mul_le_mul_of_nonneg_left lower_six (Nat.cast_nonneg (α:=ℝ) d)
  have hc := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) m)
  have hm' : 220 ≤ (m:ℝ) := by exact_mod_cast hm
  linarith [log_cost m hm1, Real.log_two_lt_d9]

private lemma nth_bound (n : ℕ) : 2*n+1 ≤ Nat.nth Nat.Prime n := by
  induction n with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ n ih =>
    by_cases hn : n = 0
    · simp [hn, Nat.nth_prime_one_eq_three]
    have hp := Nat.add_two_le_nth_prime n
    have hq := (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime) (Nat.lt_succ_self n)
    change Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n+1) at hq
    obtain ⟨a,ha⟩ := (Nat.prime_nth_prime n).odd_of_ne_two (by omega)
    obtain ⟨b,hb⟩ := (Nat.prime_nth_prime (n+1)).odd_of_ne_two (by omega)
    omega

lemma product_eq (n : ℕ) :
    (∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) = primorial (Nat.nth Nat.Prime n - 1) := by
  unfold primorial
  have hp := (Nat.prime_nth_prime n).two_le
  refine Finset.prod_bij (fun i _ => Nat.nth Nat.Prime i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have hlt := (Nat.nth_lt_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).mpr (Finset.mem_range.mp hi)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_nth_prime i⟩
  · intro i _ j _ h
    exact (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).injective h
  · intro q hq
    obtain ⟨hl,hp'⟩ := Finset.mem_filter.mp hq
    obtain ⟨i,rfl⟩ := Nat.subset_range_nth (p := Nat.Prime) hp'
    have := Finset.mem_range.mp hl
    exact ⟨i, Finset.mem_range.mpr
      ((Nat.nth_lt_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).mp (by omega)), rfl⟩

end PrimorialEstimate

theorem OMA.solution : OMA.R_OeisA38771_conjecture2_R1_H2_R1_H1_R1.H1 := by
  intro n hn
  dsimp only
  rw [PrimorialEstimate.product_eq]
  have hp := PrimorialEstimate.nth_bound n
  exact (PrimorialEstimate.primorial_log _ (by omega)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (by norm_num))
