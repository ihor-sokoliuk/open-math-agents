import OMAReductions.R_OeisA117027_conjecture_R1_H1_R3

/-!
Credit: @ihor-sokoliuk. Finite van der Corput inequality by summing the
translates of the zero extension and applying Cauchy–Schwarz. All endpoints
are exact, including when the lag is at least the sample length.
-/

namespace OMA.PaddedShifts

open Finset

lemma translated (v : ℕ → ℝ) (N H h : ℕ) (le : h ≤ H) :
    (∑ n ∈ range (N+H), if h ≤ n ∧ n-h < N then v (n-h) else 0) =
    ∑ n ∈ range N, v n := by
  rw [show N+H = h+(N+(H-h)) by omega, sum_range_add]
  have initial : (∑ n ∈ range h, if h ≤ n ∧ n-h < N then v (n-h) else 0) = 0 := by
    apply sum_eq_zero
    intro n hn
    have := mem_range.mp hn
    rw [if_neg (by omega)]
  rw [initial, zero_add, sum_range_add]
  have final : (∑ n ∈ range (H-h),
      if h ≤ h+(N+n) ∧ h+(N+n)-h < N then v (h+(N+n)-h) else 0) = 0 := by
    apply sum_eq_zero
    intro n _
    rw [if_neg (by omega)]
  rw [final, add_zero]
  apply sum_congr rfl
  intro n hn
  have := mem_range.mp hn
  rw [if_pos (by omega), Nat.add_sub_cancel_left]

lemma overlap (u : ℕ → ℝ) (N H i j : ℕ) (ij : j ≤ i) (ih : i ≤ H) :
    let f := fun (n h : ℕ) => if h ≤ n ∧ n-h < N then u (n-h) else 0
    (∑ n ∈ range (N+H), f n i * f n j) =
      ∑ n ∈ range (N-(i-j)), u n * u (n+(i-j)) := by
  intro f
  rw [← translated (fun n => u n * u (n+(i-j))) (N-(i-j)) (H+(N-(N-(i-j)))) i (by omega),
    show N-(i-j)+(H+(N-(N-(i-j)))) = N+H by omega]
  apply sum_congr rfl
  intro n _
  unfold f
  by_cases ok : i ≤ n ∧ n-i < N-(i-j)
  · rw [if_pos ok, if_pos (show i ≤ n ∧ n-i < N by omega),
      if_pos (show j ≤ n ∧ n-j < N by omega), show n-j = n-i+(i-j) by omega]
  · rw [if_neg ok]
    by_cases inI : i ≤ n ∧ n-i < N
    · rw [if_neg (show ¬ (j ≤ n ∧ n-j < N) by omega), mul_zero]
    · rw [if_neg inI, zero_mul]

lemma square (v : ℕ → ℝ) (H : ℕ) :
    (∑ i ∈ range H, v i)^2 = (∑ i ∈ range H, v i * v i) +
      2 * (∑ i ∈ range H, ∑ j ∈ range i, v i * v j) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, ← mul_sum]
    nlinarith only [ih]

lemma energy (u : ℕ → ℝ) (N H : ℕ) (bounded : ∀ n, |u n| ≤ 1) :
    let f := fun (n h : ℕ) => if h ≤ n ∧ n-h < N then u (n-h) else 0
    (∑ n ∈ range (N+H), (∑ i ∈ range H, f n i)^2) ≤
      (H : ℝ)*N + 2*(∑ i ∈ range H, ∑ j ∈ range i,
        ∑ n ∈ range (N-(i-j)), u n * u (n+(i-j))) := by
  intro f
  have diag (i : ℕ) (hi : i ∈ range H) : (∑ n ∈ range (N+H), f n i * f n i) ≤ (N : ℝ) := by
    have eq := overlap u N H i i le_rfl (mem_range.mp hi).le
    change (∑ n ∈ range (N+H), f n i * f n i) = _ at eq
    simp only [Nat.sub_self, Nat.sub_zero, Nat.add_zero] at eq
    rw [eq]
    calc
      _ ≤ ∑ _n ∈ range N, (1 : ℝ) := by
        apply sum_le_sum
        intro n _
        have h := abs_le.mp (bounded n)
        nlinarith only [h.1, h.2]
      _ = _ := by simp
  have off :
      (∑ n ∈ range (N+H), ∑ i ∈ range H, ∑ j ∈ range i, f n i*f n j) =
        ∑ i ∈ range H, ∑ j ∈ range i, ∑ n ∈ range (N-(i-j)), u n*u (n+(i-j)) := by
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro i hi
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro j hj
    exact overlap u N H i j (mem_range.mp hj).le (mem_range.mp hi).le
  simp_rw [square]
  rw [sum_add_distrib, ← mul_sum, off, sum_comm]
  apply add_le_add_left
  simpa using sum_le_sum diag

end OMA.PaddedShifts

open Finset OMA.PaddedShifts

theorem OMA.solution : OMA.R_OeisA117027_conjecture_R1_H1_R3.H2 := by
  intro u bounded N H
  let f := fun (n h : ℕ) => if h ≤ n ∧ n-h < N then u (n-h) else 0
  let W := fun n => ∑ i ∈ range H, f n i
  have mass : (∑ n ∈ range (N+H), W n) = (H : ℝ) * ∑ n ∈ range N, u n := by
    unfold W
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ range H, ∑ n ∈ range N, u n := by
        apply sum_congr rfl
        intro i hi
        exact translated u N H i (mem_range.mp hi).le
      _ = _ := by simp
  have cs := sq_sum_le_card_mul_sum_sq (s := range (N+H)) (f := W)
  rw [mass, card_range, Nat.cast_add] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left (energy u N H bounded) (by positivity))
