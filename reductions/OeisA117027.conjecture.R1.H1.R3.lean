import OMAReductions.R_OeisA117027_conjecture_R1

/-!
Credit: @ihor-sokoliuk. A van der Corput criterion for the sign ratio.
Only an upper estimate for the signed triangular mean of correlations
at positive lags is needed. No particular limit is prescribed.
-/

namespace OMA.R_OeisA117027_conjecture_R1_H1_R3

open Filter Finset OeisA117027

/-- Each lag h from 1 through H−1 occurs H−h times. The sum at that lag
only uses pairs fully contained in the first N terms. -/
def H1 : Prop :=
  ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧
    let u := fun n : ℕ => (if 0 < a (n+1) then (1 : ℝ) else 0) - α
    ∀ δ : ℝ, 0 < δ → ∀ K : ℕ, ∃ H : ℕ, K ≤ H ∧
      ∀ᶠ N : ℕ in atTop,
        (∑ i ∈ range H, ∑ j ∈ range i, ∑ n ∈ range (N-(i-j)),
          u n * u (n+(i-j))) ≤ δ * (H : ℝ)^2 * N

/-- A finite real van der Corput bound with exact truncation of positive lags. -/
def H2 : Prop :=
  ∀ (u : ℕ → ℝ), (∀ n, |u n| ≤ 1) → ∀ N H : ℕ,
    ((H : ℝ) * ∑ n ∈ range N, u n)^2 ≤
      ((N : ℝ) + H) * ((H : ℝ) * N +
        2 * (∑ i ∈ range H, ∑ j ∈ range i, ∑ n ∈ range (N-(i-j)),
          u n * u (n+(i-j))))

lemma determinant_ne (n : ℕ) : a (n+1) ≠ 0 := by
  have prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let k := 4*(n+1)
  have h (j : ℕ) (lt : k-4 < j) :
      ¬ Nat.nth Nat.Prime (k-4) ∣ Nat.nth Nat.Prime j := by
    intro d
    exact (mono lt).ne' (((prime j).dvd_iff_eq (prime (k-4)).ne_one).mp d)
  intro zero
  rw [a, if_pos (Nat.succ_pos n)] at zero
  have eq : Nat.nth Nat.Prime (k-4)*Nat.nth Nat.Prime (k-1) =
      Nat.nth Nat.Prime (k-3)*Nat.nth Nat.Prime (k-2) := by
    have e := sub_eq_zero.mp zero
    dsimp only at e
    exact_mod_cast e
  have d := (prime (k-4)).dvd_mul.mp (show Nat.nth Nat.Prime (k-4) ∣
      Nat.nth Nat.Prime (k-3)*Nat.nth Nat.Prime (k-2) by rw [← eq]; exact dvd_mul_right _ _)
  exact d.elim (h _ (by unfold k; omega)) (h _ (by unfold k; omega))

lemma counts (N : ℕ) : positiveCount N + negativeCount N = N := by
  unfold positiveCount negativeCount
  induction N with
  | zero => simp
  | succ n ih =>
    rcases lt_or_gt_of_ne (determinant_ne n) with lt|gt
    · simp [List.range_succ, lt, not_lt.mpr lt.le, ih, ← Nat.add_assoc]
    · simp [List.range_succ, gt, not_lt.mpr gt.le]
      omega

lemma centered (N : ℕ) (α : ℝ) :
    (∑ n ∈ range N, ((if 0 < a (n+1) then (1 : ℝ) else 0) - α)) =
      (positiveCount N : ℝ) - (N : ℝ)*α := by
  unfold positiveCount
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : 0 < a (n+1) <;> simp [List.range_succ, h] <;> ring

lemma control (s t H N ε : ℝ) (he : 0 < ε) (hh : 0 < H) (hn : H ≤ N)
    (size : 4 < ε^2 * H)
    (bound : (H*s)^2 ≤ (N+H)*(H*N+2*t)) (small : t ≤ ε^2/8 * H^2 * N) :
    |s/N| < ε := by
  have np := hh.trans_le hn
  have coeff : H*N < ε^2/4 * H^2 * N := by
    apply mul_lt_mul_of_pos_right _ np
    nlinarith only [mul_lt_mul_of_pos_right size hh]
  have lt : (H*s)^2 < (H*(ε*N))^2 := by
    calc
      _ ≤ (N+H)*(H*N+2*(ε^2/8*H^2*N)) := bound.trans (by gcongr)
      _ ≤ (2*N)*(H*N+2*(ε^2/8*H^2*N)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      _ < (2*N)*(ε^2/4*H^2*N+2*(ε^2/8*H^2*N)) := by gcongr
      _ = _ := by ring
  have abs := sq_lt_sq.mp lt
  rw [abs_mul, abs_of_pos hh, abs_of_pos (mul_pos hh (mul_pos he np))] at abs
  rw [abs_div, abs_of_pos np, div_lt_iff₀ np]
  exact lt_of_mul_lt_mul_left abs hh.le

lemma mean_zero (vdc : H2) (u : ℕ → ℝ) (bounded : ∀ n, |u n| ≤ 1)
    (corr : ∀ δ : ℝ, 0 < δ → ∀ K : ℕ, ∃ H : ℕ, K ≤ H ∧
      ∀ᶠ N : ℕ in atTop,
        (∑ i ∈ range H, ∑ j ∈ range i, ∑ n ∈ range (N-(i-j)),
          u n * u (n+(i-j))) ≤ δ * (H : ℝ)^2 * N) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, u n)/(N : ℝ)) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨K, hk⟩ := exists_nat_gt (4/ε^2)
  obtain ⟨H, kh, upper⟩ := corr (ε^2/8) (by positivity) K
  have lt : 4/ε^2 < (H : ℝ) := hk.trans_le (by exact_mod_cast kh)
  have hh : 0 < (H : ℝ) := lt_of_le_of_lt (by positivity) lt
  have size : 4 < ε^2 * (H : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < ε^2)).mp lt
  filter_upwards [upper, eventually_ge_atTop H] with N h hn
  rw [Real.dist_eq, sub_zero]
  exact control _ _ _ _ ε he hh (by exact_mod_cast hn) size (vdc u bounded N H) h

lemma ratio_limit (α : ℝ) (ha : α < 1)
    (prop : Tendsto (fun n : ℕ => (positiveCount n : ℝ) / n) atTop (nhds α)) :
    Tendsto ratioSeq atTop (nhds (α / (1-α))) := by
  have neg : Tendsto (fun n : ℕ => (negativeCount n : ℝ) / n) atTop (nhds (1-α)) := by
    refine (tendsto_const_nhds.sub prop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have nz : (n : ℝ) ≠ 0 := by positivity
    have split : (positiveCount n : ℝ) + negativeCount n = n := by exact_mod_cast counts n
    field_simp
    linarith
  refine (prop.div neg (sub_pos.mpr ha).ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have nz : (n : ℝ) ≠ 0 := by positivity
  rw [Pi.div_apply, div_div_div_cancel_right₀ nz, ratioSeq]
  split
  · rename_i h
    simp [h]
  · rfl

theorem main : H1 → H2 → OMA.R_OeisA117027_conjecture_R1.H1 := by
  rintro ⟨α, ha, lt, corr⟩ vdc
  let u := fun n : ℕ => (if 0 < a (n+1) then (1 : ℝ) else 0) - α
  have b (n) : |u n| ≤ 1 := by
    unfold u
    rw [abs_le]
    split <;> constructor <;> linarith
  have zero := mean_zero vdc u b corr
  refine ⟨α/(1-α), ratio_limit α lt ?_⟩
  have h := zero.add (tendsto_const_nhds (x := α))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have nz : (n : ℝ) ≠ 0 := by positivity
  dsimp only [u]
  rw [centered]
  field_simp
  ring

end OMA.R_OeisA117027_conjecture_R1_H1_R3
