import OMAReductions.R_burdzy_twin_peaks_grid_R1_H1_R1

/-!
# The quarter-turn identity for directed grid cuts

Credit: @ihor-sokoliuk
-/

open Finset SimpleGraph OMA.S_burdzy_twin_peaks_grid
open scoped Classical

namespace GridCuts

variable {n : ℕ}

lemma path_lower {a b : Fin n} (p : (pathGraph n).Walk a b) :
    a.val - b.val + (b.val - a.val) ≤ p.length := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    rw [pathGraph_adj] at h
    rw [Walk.length_cons]
    omega

lemma path_upper (a b : Fin n) (hle : a.val ≤ b.val) :
    (pathGraph n).dist a b ≤ b.val - a.val := by
  by_cases h : a.val = b.val
  · rw [Fin.ext h,dist_self]
    exact Nat.zero_le _
  let z : Fin n := ⟨a.val + 1, by omega⟩
  have had : (pathGraph n).Adj a z := pathGraph_adj.mpr (.inl rfl)
  have hz : z.val = a.val + 1 := rfl
  have hstep := had.reachable.dist_triangle_left b
  rw [dist_eq_one_iff_adj.mpr had] at hstep
  have hrest := path_upper z b (by omega)
  omega
termination_by b.val - a.val
decreasing_by omega

lemma path_dist (a b : Fin n) :
    (pathGraph n).dist a b = a.val - b.val + (b.val - a.val) := by
  obtain ⟨p,hp⟩ := (pathGraph_preconnected n a b).exists_walk_length_eq_dist
  refine le_antisymm ?_ ((path_lower p).trans_eq hp)
  rcases le_total a.val b.val with h|h
  · exact (path_upper a b h).trans (Nat.le_add_left _ _)
  · rw [dist_comm]
    exact (path_upper b a h).trans (Nat.le_add_right _ _)

/-- The square grid has the Manhattan metric. -/
lemma manhattan (p q : Fin n × Fin n) :
    (grid n).dist p q = (q.1.val - p.1.val) + (q.2.val - p.2.val) +
      (p.1.val - q.1.val) + (p.2.val - q.2.val) := by
  have h := pathGraph_preconnected n
  rw [grid, SimpleGraph.dist, edist_boxProd,
    ← (h p.1 q.1).coe_dist_eq_edist, ← (h p.2 q.2).coe_dist_eq_edist,
    ← Nat.cast_add, ENat.toNat_natCast, path_dist, path_dist]
  omega

lemma directed (a b : Fin n) (z : ℝ) :
    (∑ i ∈ range n, if a.val ≤ i ∧ i < b.val then z else 0) = z * ↑(b.val - a.val) := by
  rw [← sum_filter]
  have h : (range n).filter (fun i => a.val ≤ i ∧ i < b.val) = Ico a.val b.val := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [h,sum_const,Nat.card_Ico,nsmul_eq_mul,mul_comm]

lemma turn (W : (Fin n × Fin n) → (Fin n × Fin n) → ℝ)
    (hW : ∀ p q, W (p.2,p.1.rev) (q.2,q.1.rev) = W p q)
    (f : (Fin n × Fin n) → (Fin n × Fin n) → ℝ) :
    (∑ p, ∑ q, W p q * f (p.2,p.1.rev) (q.2,q.1.rev)) = ∑ p, ∑ q, W p q * f p q := by
  let r : Equiv.Perm (Fin n × Fin n) :=
    ⟨fun p => (p.2,p.1.rev),fun p => (p.2.rev,p.1),by intro p; simp,by intro p; simp⟩
  calc
    _ = ∑ p, ∑ q, W (r p) (r q) * f (r p) (r q) := by
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      rw [show W (r p) (r q) = W p q from hW p q]
      rfl
    _ = ∑ p, ∑ q, W p q * f p q := by
      simp_rw [show ∀ p, (∑ q, W (r p) (r q) * f (r p) (r q)) = ∑ q, W (r p) q * f (r p) q
        from fun p => Equiv.sum_comp r (fun q => W (r p) q * f (r p) q)]
      exact Equiv.sum_comp r (fun p => ∑ q, W p q * f p q)

lemma rev_gap (a b : Fin n) : b.rev.val - a.rev.val = a.val - b.val := by
  change n - (b.val + 1) - (n - (a.val + 1)) = _
  omega

end GridCuts

open GridCuts

theorem OMA.solution : OMA.R_burdzy_twin_peaks_grid_R1_H1_R1.H2 := by
  intro n
  constructor
  · intro p q
    rw [manhattan]
    omega
  intro W hW
  have h1 := turn W hW (fun p q => ↑(q.1.val - p.1.val))
  have h2 := turn W hW (fun p q => ↑(q.2.val - p.2.val))
  have h3 := turn W hW (fun p q => ↑(p.1.val - q.1.val))
  dsimp only at h1 h2 h3
  simp_rw [rev_gap] at h2
  have hcut : (∑ i ∈ range n, ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      if p.1.val ≤ i ∧ i < q.1.val then W p q else 0) = ∑ p, ∑ q, W p q * ↑(q.1.val - p.1.val) := by
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun q _ => directed p.1 q.1 (W p q)
  rw [hcut]
  simp_rw [ manhattan, Nat.cast_add, mul_add, sum_add_distrib]
  rw [h3,h2,h1]
  ring

