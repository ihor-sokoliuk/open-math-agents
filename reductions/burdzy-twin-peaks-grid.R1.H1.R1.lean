import OMAReductions.R_burdzy_twin_peaks_grid_R1
import Mathlib

/-!
# Directed cuts for interior chord gains

Credit: @ihor-sokoliuk
The statement by @SulkBash uses the square grid with its boundary.
The chord gains below are from the parent reduction by @jsk1004ha.
Source: https://github.com/lefttosolve2/open-math-agents/pull/242689
The even-grid first-coordinate reduction of @pankajarm in
reductions/burdzy-twin-peaks-grid.R3.H1.R1.lean treats all peaks.
Here the interior restriction and all grid sizes are retained.
-/

namespace OMA.R_burdzy_twin_peaks_grid_R1_H1_R1

open Filter Finset OMA.S_burdzy_twin_peaks_grid
open scoped Topology Classical

/-- Average directed horizontal crossings of the interior gains.
The denominator includes the gain of every ordered pair of distinct vertices. -/
def H1 : Prop :=
  let count (n : ℕ) (p : Fin n × Fin n) (A : (Fin n × Fin n) → (Fin n × Fin n) → Prop) :=
    Nat.card {f : Labeling n // (∀ v, f v ≤ f p) ∧ (∀ v, (∀ w, A v w → f w < f v) ↔ v = p)}
  let gain (n : ℕ) (p q : Fin n × Fin n) : ℝ :=
    ↑(count n p (fun u v => (grid n).Adj u v ∨
      (u ≠ v ∧ ((u = p ∧ v = q) ∨ (u = q ∧ v = p)))) - count n p (grid n).Adj)
  let I (n : ℕ) (p : Fin n × Fin n) :=
    0 < p.1.val ∧ p.1.val + 1 < n ∧ 0 < p.2.val ∧ p.2.val + 1 < n
  let W (n : ℕ) (p q : Fin n × Fin n) := if p ≠ q ∧ I n p ∧ I n q then gain n p q else 0
  let D (n : ℕ) := ∑ p, ∑ q, if p ≠ q then gain n p q else 0
  Tendsto (fun n : ℕ =>
    (∑ i ∈ range n, ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      if p.1.val ≤ i ∧ i < q.1.val then W n p q else 0) / n / D n) atTop (𝓝 0)

/-- Exact cut formula for any weight invariant under simultaneous quarter-turns.
The Manhattan formula also gives a uniform normalized diameter bound. -/
def H2 : Prop :=
  ∀ (n : ℕ), (∀ p q : Fin n × Fin n, (grid n).dist p q ≤ 2 * n) ∧
    ∀ W : (Fin n × Fin n) → (Fin n × Fin n) → ℝ,
    (∀ p q, W (p.2,p.1.rev) (q.2,q.1.rev) = W p q) →
    (∑ p, ∑ q, W p q * ((grid n).dist p q : ℝ)) =
      4 * ∑ i ∈ range n, ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, if p.1.val ≤ i ∧ i < q.1.val then W p q else 0

/-- Reindex both the maximum constraint and the full peak test. -/
lemma count_equiv {n : ℕ} (r : Equiv.Perm (Fin n × Fin n)) (p : Fin n × Fin n)
    (A B : (Fin n × Fin n) → (Fin n × Fin n) → Prop)
    (hr : ∀ u v, B (r u) (r v) ↔ A u v) :
    Nat.card {f : Labeling n // (∀ v, f v ≤ f (r p)) ∧
        (∀ v, (∀ w, B v w → f w < f v) ↔ v = r p)} =
    Nat.card {f : Labeling n // (∀ v, f v ≤ f p) ∧
        (∀ v, (∀ w, A v w → f w < f v) ↔ v = p)} := by
  let e : Equiv.Perm (Labeling n) :=
    ⟨fun f => r.trans f, fun f => r.symm.trans f,
      by intro f; ext x; simp, by intro f; ext x; simp⟩
  apply Nat.card_congr
  refine e.subtypeEquiv ?_
  intro f
  refine and_congr (r.forall_congr (fun _ => Iff.rfl)).symm ?_
  symm
  refine r.forall_congr (fun x => iff_congr ?_ r.injective.eq_iff.symm)
  refine r.forall_congr (fun y => imp_congr (hr x y).symm Iff.rfl)

/-- Two elementary estimates for the normalized interior first moment and
its strict tail. No nonvanishing hypothesis on the total mass is needed. -/
lemma estimates {α : Type} [Fintype α] (W d : α → α → ℝ) (D ε : ℝ)
    (hW : ∀ p q, 0 ≤ W p q) (hd : ∀ p q, 0 ≤ d p q ∧ d p q ≤ 2)
    (hm : (∑ p, ∑ q, W p q) ≤ D) (hε : 0 ≤ ε) :
    let M := (∑ p, ∑ q, W p q * d p q) / D
    let T := (∑ p, ∑ q, if ε < d p q then W p q else 0) / D
    0 ≤ T ∧ ε * T ≤ M ∧ M ≤ ε + 2 * T := by
  have hD : 0 ≤ D := le_trans (sum_nonneg (fun p _ => sum_nonneg (fun q _ => hW p q))) hm
  dsimp only
  refine ⟨div_nonneg (sum_nonneg (fun p _ => sum_nonneg (fun q _ =>
    ite_nonneg (hW p q) le_rfl))) hD,?_,?_⟩
  · rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hD
    simp_rw [mul_sum]
    refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
    split_ifs with h
    · rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left h.le (hW p q)
    · rw [mul_zero]
      exact mul_nonneg (hW p q) (hd p q).1
  · have hu : ε * ((∑ p, ∑ q, W p q) / D) ≤ ε := by
      exact mul_le_of_le_one_right hε ((div_le_div_of_nonneg_right hm hD).trans (div_self_le_one D))
    refine le_trans ?_ (add_le_add_left hu _)
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ hD
    simp_rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
    split_ifs with h
    · exact le_add_of_nonneg_of_le (mul_nonneg hε (hW p q))
        (by rw [mul_comm (2 : ℝ)]; exact mul_le_mul_of_nonneg_left (hd p q).2 (hW p q))
    · rw [mul_zero,add_zero,mul_comm ε]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt h) (hW p q)

lemma criterion (M : ℕ → ℝ) (T : ℕ → ℕ → ℝ)
    (h : ∀ n k, 0 ≤ T n k ∧ 1 / (k + 1 : ℝ) * T n k ≤ M n ∧
      M n ≤ 1 / (k + 1 : ℝ) + 2 * T n k) :
    Tendsto M atTop (𝓝 0) ↔ ∀ k, Tendsto (fun n => T n k) atTop (𝓝 0) := by
  constructor
  · intro hm k
    have hh : Tendsto (fun n => (k+1 : ℝ) * M n) atTop (𝓝 0) := by
      simpa using hm.const_mul (k+1 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun n => (h n k).1) ?_
    intro n
    have hk : 0 < (k+1 : ℝ) := by positivity
    have ht := (h n k).2.1
    rw [one_div, inv_mul_le_iff₀ hk] at ht
    exact ht
  · intro ht
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos hε)
    filter_upwards [(ht k).eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))] with n hn
    have hn' : T n k < ε / 4 := hn
    have hm : 0 ≤ M n := le_trans (mul_nonneg (by positivity) (h n k).1) (h n k).2.1
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hm]
    linarith [(h n k).2.2]

/-- In fact the one directed crossing limit is equivalent to the entire
interior tail statement, given the unconditional geometry in H2. -/
lemma cut_iff (geometry : H2) : H1 ↔ OMA.R_burdzy_twin_peaks_grid_R1.H1 := by
  let count (n : ℕ) (p : Fin n × Fin n) (A : (Fin n × Fin n) → (Fin n × Fin n) → Prop) :=
    Nat.card {f : Labeling n // (∀ v, f v ≤ f p) ∧ (∀ v, (∀ w, A v w → f w < f v) ↔ v = p)}
  let gain (n : ℕ) (p q : Fin n × Fin n) : ℝ :=
    ↑(count n p (fun u v => (grid n).Adj u v ∨
      (u ≠ v ∧ ((u = p ∧ v = q) ∨ (u = q ∧ v = p)))) - count n p (grid n).Adj)
  let I (n : ℕ) (p : Fin n × Fin n) :=
    0 < p.1.val ∧ p.1.val + 1 < n ∧ 0 < p.2.val ∧ p.2.val + 1 < n
  let W (n : ℕ) (p q : Fin n × Fin n) := if p ≠ q ∧ I n p ∧ I n q then gain n p q else 0
  let D (n : ℕ) := ∑ p, ∑ q, if p ≠ q then gain n p q else 0
  let d (n : ℕ) (p q : Fin n × Fin n) := ((grid n).dist p q : ℝ) / n
  let T (n k : ℕ) := (∑ p, ∑ q,
    if p ≠ q ∧ 1 / (k + 1 : ℝ) < d n p q ∧ I n p ∧ I n q then gain n p q else 0) / D n
  let M (n : ℕ) := (∑ p, ∑ q, W n p q * d n p q) / D n
  let C (n : ℕ) := (∑ i ∈ range n, ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
    if p.1.val ≤ i ∧ i < q.1.val then W n p q else 0) / n / D n
  have hrot (n : ℕ) (p q : Fin n × Fin n) :
      W n (p.2,p.1.rev) (q.2,q.1.rev) = W n p q := by
    let r : Equiv.Perm (Fin n × Fin n) :=
      ⟨fun p => (p.2,p.1.rev),fun p => (p.2.rev,p.1),by intro p; simp,by intro p; simp⟩
    have rev (a : Fin n) : a.rev.val = n - (a.val + 1) := rfl
    have hI (x : Fin n × Fin n) : I n (r x) ↔ I n x := by
      change I n (x.2,x.1.rev) ↔ I n x
      simp only [I,rev]
      omega
    have ha (x y : Fin n × Fin n) : (grid n).Adj (r x) (r y) ↔ (grid n).Adj x y := by
      change (grid n).Adj (x.2,x.1.rev) (y.2,y.1.rev) ↔ _
      simp only [grid,SimpleGraph.boxProd_adj,SimpleGraph.pathGraph_adj,Fin.ext_iff,rev]
      omega
    have hg : gain n (r p) (r q) = gain n p q := by
      unfold gain count
      congr 2
      · exact count_equiv r p _ _ (fun x y => by simp only [ha,ne_eq,r.injective.eq_iff])
      · exact count_equiv r p _ _ ha
    change W n (r p) (r q) = W n p q
    simp only [W,hg,hI,ne_eq,r.injective.eq_iff]
  have hm (n : ℕ) : M n = 4 * C n := by
    unfold M C d
    simp_rw [← mul_div_assoc,← sum_div]
    rw [(geometry n).2 (W n) (hrot n)]
  have hwt (n : ℕ) (p q : Fin n × Fin n) : 0 ≤ W n p q := by
    unfold W gain
    split_ifs <;> positivity
  have hb (n : ℕ) : (∑ p, ∑ q, W n p q) ≤ D n := by
    refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
    by_cases he : p ≠ q
    · rw [if_pos he]
      unfold W
      split_ifs
      · exact le_rfl
      · unfold gain
        positivity
    · simp [W,he]
  have hd (n : ℕ) (p q : Fin n × Fin n) : 0 ≤ d n p q ∧ d n p q ≤ 2 := by
    have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt p.1.isLt
    unfold d
    refine ⟨by positivity, (div_le_iff₀ hn).mpr ?_⟩
    exact_mod_cast (geometry n).1 p q
  have bounds (n k : ℕ) : 0 ≤ T n k ∧ 1 / (k + 1 : ℝ) * T n k ≤ M n ∧
      M n ≤ 1 / (k + 1 : ℝ) + 2 * T n k := by
    have he : T n k = (∑ p, ∑ q,
        if 1 / (k+1 : ℝ) < d n p q then W n p q else 0) / D n := by
      unfold T
      congr 1
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      by_cases h : 1 / (k+1 : ℝ) < d n p q <;> simp [W,h,-one_div]
    rw [he]
    exact estimates (W n) (d n) (D n) _ (hwt n) (hd n) (hb n) (by positivity)
  change Tendsto C atTop (𝓝 0) ↔ ∀ k, Tendsto (fun n => T n k) atTop (𝓝 0)
  rw [← criterion M T bounds]
  constructor
  · intro h
    have h' : Tendsto (fun n => 4 * C n) atTop (𝓝 0) := by simpa using h.const_mul 4
    exact h'.congr (fun n => (hm n).symm)
  · intro h
    have h' : Tendsto (fun n => M n / 4) atTop (𝓝 0) := by simpa using h.div_const 4
    exact h'.congr (fun n => by rw [hm]; ring)

theorem main : H1 → H2 → OMA.R_burdzy_twin_peaks_grid_R1.H1 := by
  intro cuts geometry
  exact (cut_iff geometry).mp cuts

end OMA.R_burdzy_twin_peaks_grid_R1_H1_R1

