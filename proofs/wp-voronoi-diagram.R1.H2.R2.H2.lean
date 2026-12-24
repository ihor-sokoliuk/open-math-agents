import OMAReductions.R_wp_voronoi_diagram_R1_H2_R2

/-!
# Radial approximation and the covering criterion

Credit: @ihor-sokoliuk

Strict points are dense by contraction about zero. In particular any
closed subset covering space by the given lattice equals the full cell.
-/

open Set Filter Topology

namespace VoronoiDisk

variable {d : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}

lemma radial {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ l ∈ L, ‖x‖ ≤ ‖x - l‖) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    ∀ l ∈ L, l ≠ 0 → 2 * inner ℝ (t • x) l < ‖l‖ ^ 2 := by
  intro l hl ne
  have h := pow_le_pow_left₀ (norm_nonneg x) (hx l hl) 2
  rw [norm_sub_sq_real] at h
  have weak : 2 * inner ℝ x l ≤ ‖l‖ ^ 2 := by linarith
  have pos : 0 < ‖l‖ ^ 2 := pow_pos (norm_pos_iff.mpr ne) 2
  rw [real_inner_smul_left, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left weak ht).trans_lt (mul_lt_of_lt_one_left pos ht')

lemma sandwich : OMA.R_wp_voronoi_diagram_R1_H2_R2.H2 := by
  intro d L P hclosed sub strict
  refine Set.Subset.antisymm sub ?_
  intro x hx
  have lim : Tendsto (fun t : ℝ ↦ t • x) (𝓝[<] 1) (𝓝 x) := by
    have h : Continuous (fun t : ℝ ↦ t • x) := by fun_prop
    simpa only [one_smul] using
      (h.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  apply hclosed.mem_of_tendsto lim
  filter_upwards [eventually_mem_nhdsWithin,
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num) :
      ∀ᶠ t : ℝ in 𝓝 1, 0 < t).filter_mono nhdsWithin_le_nhds] with t hlt hpos
  exact strict _ (radial hx hpos.le hlt)

/-- One-sided containment and a covering suffice. There is no
disjointness assumption and no convexity assumption on P. -/
lemma of_cover {P : Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : IsClosed P) (sub : P ⊆ {x | ∀ l ∈ L, ‖x‖ ≤ ‖x - l‖})
    (cover : ∀ x, ∃ l ∈ L, x - l ∈ P) :
    P = {x | ∀ l ∈ L, ‖x‖ ≤ ‖x - l‖} := by
  apply sandwich d L P hclosed sub
  intro x strict
  obtain ⟨l, hl, hxl⟩ := cover x
  by_cases h : l = 0
  · simpa [h] using hxl
  have comp := sub hxl (-l) (neg_mem hl)
  rw [sub_neg_eq_add, sub_add_cancel] at comp
  have sq := pow_le_pow_left₀ (norm_nonneg _) comp 2
  rw [norm_sub_sq_real] at sq
  linarith [strict l hl h]

end VoronoiDisk

theorem OMA.solution : OMA.R_wp_voronoi_diagram_R1_H2_R2.H2 :=
  VoronoiDisk.sandwich

