import OMAReductions.R_Erdos1030_erdos_1030_R2_H2_R2

/-!
# Recovering first differences from logarithmic-scale growth

Credit: @ihor-sokoliuk

The theorem is for arbitrary real sequences. At n take the same integer
width h = n / (C+1) on both sides. This fits the slow-decrease window
even when that window is based at the earlier index n-h.
-/

open Filter Finset
open scoped Topology

namespace LocalSecants

/-- A forward lower bound and a backward upper bound for the secants,
without a convergence or sign hypothesis on f. -/
lemma secants (f : ℕ → ℝ) (n h : ℕ) (hh : h ≤ n) (δ : ℝ)
    (hf : ∀ j, n ≤ j → j < n+h → f (n+1) - f n ≤ f (j+1) - f j + δ)
    (hb : ∀ j, n-h ≤ j → j < n → f (j+1) - f j ≤ f (n+1) - f n + δ) :
    h * (f (n+1) - f n - δ) ≤ f (n+h) - f n ∧
      f n - f (n-h) ≤ h * (f (n+1) - f n + δ) := by
  constructor
  · calc
      _ = ∑ _i ∈ range h, (f (n+1) - f n - δ) := by simp [mul_sub]
      _ ≤ ∑ i ∈ range h, (f (n+(i+1)) - f (n+i)) := by
        apply sum_le_sum
        intro i hi
        rw [← Nat.add_assoc]
        exact sub_le_iff_le_add.mpr (hf (n+i) (by omega) (by have := mem_range.mp hi; omega))
      _ = _ := sum_range_sub (fun i => f (n+i)) h
  · calc
      _ = ∑ i ∈ range h, (f (n-h+(i+1)) - f (n-h+i)) := by
        rw [sum_range_sub (fun i => f (n-h+i)), Nat.sub_add_cancel hh, Nat.add_zero]
      _ ≤ ∑ _i ∈ range h, (f (n+1) - f n + δ) := by
        apply sum_le_sum
        intro i hi
        rw [← Nat.add_assoc]
        exact hb (n-h+i) (by omega) (by have := mem_range.mp hi; omega)
      _ = _ := by simp [mul_add]

/-- Endpoint errors at indices at most K times the secant width.
This uniform bound permits integer rounding in the choice of width. -/
lemma endpoint {f : ℕ → ℝ} {L ε : ℝ} (hε : 0 < ε) {K h i : ℕ}
    (hK : 0 < K) (hi : 0 < i) (hiK : i ≤ K * h)
    (hs : dist (f i / i) L < ε / 4 / K) :
    |f i - L * i| < ε / 4 * h := by
  have hir : (0 : ℝ) < i := by exact_mod_cast hi
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hb : (i : ℝ) ≤ (K : ℝ) * h := by exact_mod_cast hiK
  rw [Real.dist_eq] at hs
  calc
    _ = |f i / i - L| * i := by
      conv_rhs => rhs; rw [← abs_of_pos hir]
      rw [← abs_mul]
      congr 1
      rw [sub_mul, div_mul_cancel₀ _ hir.ne']
    _ < (ε / 4 / K) * i := mul_lt_mul_of_pos_right hs hir
    _ ≤ (ε / 4 / K) * ((K : ℝ) * h) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hKr.ne']

/-- At a large index n, the slow-decrease condition is applicable on
both sides, and all three slope evaluations are in the same tail. -/
lemma window {n C N : ℕ} (hc : 1 ≤ C) (hn : 2 * (N+C+1) ≤ n) :
    let h := n / (C+1)
    0 < h ∧ N+1 ≤ n-h ∧ C*h ≤ n-h ∧ n+h ≤ (3 * (C+1)) * h := by
  let h := n / (C+1)
  have ha : (C+1)*h ≤ n := Nat.mul_div_le n (C+1)
  have hb : 0 < h := Nat.div_pos (by omega) (by omega)
  have he : n % (C+1) + (C+1)*h = n := Nat.mod_add_div n (C+1)
  have hm := Nat.mod_lt n (show 0 < C+1 by omega)
  have hl : h ≤ C*h := Nat.le_mul_of_pos_left _ hc
  have hr : C+1 ≤ (C+1)*h := Nat.le_mul_of_pos_right _ hb
  change 0 < h ∧ N+1 ≤ n-h ∧ C*h ≤ n-h ∧ n+h ≤ (3 * (C+1)) * h
  rw [Nat.mul_assoc]
  rw [Nat.add_mul, Nat.one_mul] at ha he hr ⊢
  omega

end LocalSecants

open LocalSecants

theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R2_H2_R2.H3 := by
  intro f L hs hslow
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C, hc, hC⟩ := hslow (ε / 2) (half_pos hε)
  let K := 3 * (C+1)
  have hK : 0 < K := by unfold K; omega
  have htail := (Metric.tendsto_nhds.mp hs (ε / 4 / K) (by positivity)).and hC
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  filter_upwards [eventually_ge_atTop (2 * (N+C+1))] with n hn
  let h := n / (C+1)
  obtain ⟨hh, hN', hw, hb⟩ : 0 < h ∧ N+1 ≤ n-h ∧ C*h ≤ n-h ∧ n+h ≤ K*h := window hc hn
  have hhn : h ≤ n := Nat.div_le_self _ _
  have hf : ∀ j, n ≤ j → j < n+h → f (n+1) - f n ≤ f (j+1) - f j + ε / 2 := by
    intro j hj hj'
    exact (hN n (by omega)).2 j hj
      ((Nat.mul_le_mul_left C (show j-n ≤ h by omega)).trans (hw.trans (Nat.sub_le _ _)))
  have hp : ∀ j, n-h ≤ j → j < n → f (j+1) - f j ≤ f (n+1) - f n + ε / 2 := by
    intro j hj hj'
    exact (hN j (by omega)).2 n hj'.le
      ((Nat.mul_le_mul_left C (show n-j ≤ h by omega)).trans (hw.trans hj))
  have he : ∀ i, n-h ≤ i → i ≤ n+h → |f i - L * i| < ε / 4 * h := by
    intro i hi hi'
    exact endpoint hε hK (by omega) (hi'.trans hb) (hN i (by omega)).1
  have hleft := abs_lt.mp (he (n-h) le_rfl (by omega))
  have hmid := abs_lt.mp (he n (Nat.sub_le _ _) (by omega))
  have hright := abs_lt.mp (he (n+h) (by omega) le_rfl)
  rw [Nat.cast_sub hhn] at hleft
  rw [Nat.cast_add] at hright
  obtain ⟨ha, hz⟩ := secants f n h hhn (ε / 2) hf hp
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  rw [Real.dist_eq, abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ hh'.le
    linarith only [hz, hleft.2, hmid.1]
  · apply lt_of_mul_lt_mul_left _ hh'.le
    linarith only [ha, hright.2, hmid.1]

