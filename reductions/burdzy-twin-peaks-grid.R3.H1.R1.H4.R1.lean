import OMAReductions.R_burdzy_twin_peaks_grid_R3_H1_R1

/-!
# The horizontal moment from counts of local inequalities

For each independent vertex set S, count all labelings that put every
vertex in S above its neighbours. They may have other peaks anywhere.
In the alternating sum, an unordered marked pair survives precisely
when it accounts for all peaks. This gives both the numerator and the
denominator of @pankajarm's horizontal moment on @SulkBash's grid.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_burdzy_twin_peaks_grid_R3_H1_R1_H4_R1

open OMA.S_burdzy_twin_peaks_grid
open Filter Topology Finset
open scoped Classical

/-- The remaining limit uses only local inequalities on unrestricted labelings. -/
def H1 : Prop :=
  let Z (n : ℕ) (w : Finset (Fin n × Fin n) → ℝ) : ℝ :=
    ∑ S ∈ (univ : Finset (Finset (Fin n × Fin n))).filter
        (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ (grid n).Adj u v),
      (Nat.card {f : Labeling n // ∀ v ∈ S, ∀ u, (grid n).Adj v u → f u < f v} : ℝ) *
        ((-1:ℝ) ^ (S.card - 2) * ∑ T ∈ S.powersetCard 2, w T)
  let span (n : ℕ) (T : Finset (Fin n × Fin n)) : ℝ :=
    (((univ.filter (fun pq : (Fin n × Fin n) × (Fin n × Fin n) =>
      pq.1 ∈ T ∧ pq.2 ∈ T)).sup
        (fun pq => (SimpleGraph.pathGraph n).dist pq.1.1 pq.2.1) : ℕ) : ℝ) / n
  Tendsto (fun k : ℕ => Z (2*k) (span (2*k)) / Z (2*k) (fun _ => 1)) atTop (𝓝 0)

/-- Inversion for an arbitrary weighted family of marked d-subsets. -/
def H2 : Prop := ∀ (V : Type) (P : Finset V) (d : ℕ) (w : Finset V → ℝ),
    (∑ S ∈ P.powerset, (-1:ℝ) ^ (S.card - d) * ∑ T ∈ S.powersetCard d, w T) =
      if P.card = d then w P else 0

theorem independent_forced {n : ℕ} (f : Labeling n) (S : Finset (Fin n × Fin n))
    (h : S ∈ (peaks f).toFinset.powerset) :
    ∀ u ∈ S, ∀ v ∈ S, ¬ (grid n).Adj u v := by
  intro u hu v hv adj
  have a : u ∈ peaks f := Set.mem_toFinset.mp (mem_powerset.mp h hu)
  have b : v ∈ peaks f := Set.mem_toFinset.mp (mem_powerset.mp h hv)
  exact lt_asymm (a v adj) (b u adj.symm)

/-- Each local count permits additional peaks. The sign cancellation works
for every weight, so the same identity also gives the normalizing mass. -/
theorem weighted (inv : H2) (n : ℕ) (w : Finset (Fin n × Fin n) → ℝ) :
  let Z (n : ℕ) (w : Finset (Fin n × Fin n) → ℝ) : ℝ :=
    ∑ S ∈ (univ : Finset (Finset (Fin n × Fin n))).filter
        (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ (grid n).Adj u v),
      (Nat.card {f : Labeling n // ∀ v ∈ S, ∀ u, (grid n).Adj v u → f u < f v} : ℝ) *
        ((-1:ℝ) ^ (S.card - 2) * ∑ T ∈ S.powersetCard 2, w T)
  Z n w = ∑ f : {f : Labeling n // HasTwoPeaks f}, w (peaks f.val).toFinset := by
  let A := fun S : Finset (Fin n × Fin n) =>
    (-1:ℝ) ^ (S.card - 2) * ∑ T ∈ S.powersetCard 2, w T
  let I := (univ : Finset (Finset (Fin n × Fin n))).filter
    (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ (grid n).Adj u v)
  let F (S : Finset (Fin n × Fin n)) (f : Labeling n) :=
    ∀ v ∈ S, ∀ u, (grid n).Adj v u → f u < f v
  have loc (S : Finset (Fin n × Fin n)) :
      (Nat.card {f : Labeling n // F S f} : ℝ) * A S =
        ∑ f : Labeling n, if S ∈ (peaks f).toFinset.powerset then A S else 0 := by
    rw [← sum_filter]
    have mem (f : Labeling n) :
        f ∈ univ.filter (fun f : Labeling n => S ∈ (peaks f).toFinset.powerset) ↔ F S f := by
      simp only [mem_filter, mem_univ, true_and, mem_powerset, Finset.subset_iff,
        Set.mem_toFinset]
      rfl
    rw [sum_subtype (p := F S) _ mem (fun _ => A S), sum_const, card_univ,
        nsmul_eq_mul, Nat.card_eq_fintype_card]
  change (∑ S ∈ I, (Nat.card {f : Labeling n // F S f} : ℝ) * A S) = _
  simp_rw [loc]
  rw [sum_comm]
  have restrict (f : Labeling n) :
      (∑ S ∈ I, if S ∈ (peaks f).toFinset.powerset then A S else 0) =
        if HasTwoPeaks f then w (peaks f).toFinset else 0 := by
    rw [← sum_filter]
    have eq : I.filter (fun S => S ∈ (peaks f).toFinset.powerset) =
        (peaks f).toFinset.powerset := by
      ext S
      exact ⟨fun h => (mem_filter.mp h).2,
        fun h => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, independent_forced f S h⟩,h⟩⟩
    rw [eq]
    unfold HasTwoPeaks
    rw [Set.ncard_eq_toFinset_card']
    have hi := inv _ (peaks f).toFinset 2 w
    by_cases ht : (peaks f).toFinset.card = 2
    · rw [if_pos ht] at hi ⊢
      exact hi
    · rw [if_neg ht] at hi ⊢
      exact hi
  simp_rw [restrict]
  rw [← sum_filter]
  exact sum_subtype (p := HasTwoPeaks) _ (by simp) (fun f => w (peaks f).toFinset)

theorem equivalent (inv : H2) :
    H1 ↔ OMA.R_burdzy_twin_peaks_grid_R3_H1_R1.H4 := by
  let Z (n : ℕ) (w : Finset (Fin n × Fin n) → ℝ) : ℝ :=
    ∑ S ∈ (univ : Finset (Finset (Fin n × Fin n))).filter
        (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ (grid n).Adj u v),
      (Nat.card {f : Labeling n // ∀ v ∈ S, ∀ u, (grid n).Adj v u → f u < f v} : ℝ) *
        ((-1:ℝ) ^ (S.card - 2) * ∑ T ∈ S.powersetCard 2, w T)
  let span (n : ℕ) (T : Finset (Fin n × Fin n)) : ℝ :=
    (((univ.filter (fun pq : (Fin n × Fin n) × (Fin n × Fin n) =>
      pq.1 ∈ T ∧ pq.2 ∈ T)).sup
        (fun pq => (SimpleGraph.pathGraph n).dist pq.1.1 pq.2.1) : ℕ) : ℝ) / n
  let gap (n : ℕ) (f : {f : Labeling n // HasTwoPeaks f}) : ℝ :=
    (((univ.filter (fun pq : (Fin n × Fin n) × (Fin n × Fin n) =>
      pq.1 ∈ peaks f.val ∧ pq.2 ∈ peaks f.val)).sup
        (fun pq => (SimpleGraph.pathGraph n).dist pq.1.1 pq.2.1) : ℕ) : ℝ) / n
  have num (n : ℕ) : Z n (span n) = ∑ f, gap n f := by
    refine (weighted inv n (span n)).trans ?_
    refine sum_congr rfl fun f _ => ?_
    simp only [span, gap, Set.mem_toFinset]
  have den (n : ℕ) : Z n (fun _ => 1) =
      (Nat.card {f : Labeling n // HasTwoPeaks f} : ℝ) := by
    refine (weighted inv n (fun _ => 1)).trans ?_
    simp [Nat.card_eq_fintype_card]
  change Tendsto (fun k : ℕ => Z (2*k) (span (2*k)) / Z (2*k) (fun _ => 1)) atTop (𝓝 0) ↔
    Tendsto (fun k : ℕ => (∑ f, gap (2*k) f) /
      (Nat.card {f : Labeling (2*k) // HasTwoPeaks f} : ℝ)) atTop (𝓝 0)
  simp_rw [num, den]

theorem main : H1 → H2 → OMA.R_burdzy_twin_peaks_grid_R3_H1_R1.H4 :=
  fun h inv => (equivalent inv).mp h

end OMA.R_burdzy_twin_peaks_grid_R3_H1_R1_H4_R1

