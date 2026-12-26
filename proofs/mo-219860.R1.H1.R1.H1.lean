import OMAReductions.R_mo_219860_R1_H1_R1

-- Credit: @ihor-sokoliuk

/-! # From local finite approximations to a uniform translation modulus

Restrict the original sets to radius two. Unit translations on the
inner disk see only these restrictions. Translation preserves the
approximation error, so one common neighborhood for the finite menu
works for all stages. -/

open Metric Set Filter MeasureTheory
open scoped ENNReal Topology symmDiff
open OMA.S_mo_219860 (Plane)

namespace OMA.DiskMenus

lemma single (E : Set Plane) (hE : MeasurableSet E) (hf : volume E ≠ ∞)
    (δ : ℝ≥0∞) (hd : 0 < δ) :
    ∀ᶠ v : Plane in 𝓝 0, volume (E ∆ ((fun x => x + v) ⁻¹' E)) < δ := by
  let f : Plane → ContinuousMap Plane Plane :=
    fun v => ⟨fun x => x+v, continuous_id.add continuous_const⟩
  have hc : Continuous f :=
    ContinuousMap.continuous_of_continuous_uncurry f (continuous_snd.add continuous_fst)
  have hp (v : Plane) : MeasurePreserving (f v) volume volume :=
    measurePreserving_add_right volume v
  have h := tendsto_measure_symmDiff_preimage_nhds_zero (hc.tendsto 0)
    (Eventually.of_forall hp) (hp 0) hE.nullMeasurableSet hf
  filter_upwards [h.eventually (gt_mem_nhds hd)] with v hv
  have hz : f 0 ⁻¹' E = E := by ext x; simp [f]
  change volume ((f v ⁻¹' E) ∆ (f 0 ⁻¹' E)) < δ at hv
  rw [hz, symmDiff_comm] at hv
  exact hv

lemma localize (A : Set Plane) (c v : Plane) (hv : dist v 0 < 1) :
    (A ∆ ((fun x => x+v) ⁻¹' A)) ∩ closedBall c 1 ⊆
      (A ∩ closedBall c 2) ∆ ((fun x => x+v) ⁻¹' (A ∩ closedBall c 2)) := by
  rintro x ⟨hx,hd⟩
  have hd1 := mem_closedBall.mp hd
  have h0 : x ∈ closedBall c 2 := mem_closedBall.mpr (by linarith)
  have h1 : x+v ∈ closedBall c 2 := by
    have h : dist (x+v) x = dist v 0 := by rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, sub_zero]
    exact mem_closedBall.mpr ((dist_triangle (x+v) x c).trans (by linarith))
  rcases hx with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact Or.inl ⟨⟨ha,h0⟩,fun h => hb h.1⟩
  · exact Or.inr ⟨⟨ha,h1⟩,fun h => hb h.1⟩

lemma transfer (B E : Set Plane) (v : Plane) :
    volume (B ∆ ((fun x => x+v) ⁻¹' B)) ≤
      volume (B ∆ E) + volume (E ∆ ((fun x => x+v) ⁻¹' E)) + volume (B ∆ E) := by
  refine (measure_symmDiff_le B ((fun x => x+v) ⁻¹' E) _).trans ?_
  apply add_le_add (measure_symmDiff_le B E _)
  rw [← preimage_symmDiff, measure_preimage_add_right, symmDiff_comm]

end OMA.DiskMenus

open OMA.DiskMenus

theorem OMA.solution : OMA.R_mo_219860_R1_H1_R1.H1 := by
  classical
  intro c A hm menu ε he
  have hδ : 0 < ε/3 := ENNReal.div_pos he.ne' ENNReal.ofNat_ne_top
  obtain ⟨M,N,hM,tail⟩ := menu _ hδ
  let B := fun n => A n ∩ closedBall c 2
  let L := M ∪ (Finset.range N).image B
  have controls : ∀ᶠ v : Plane in 𝓝 0, ∀ E ∈ L,
      volume (E ∆ ((fun x => x+v) ⁻¹' E)) < ε/3 := by
    rw [eventually_all_finset]
    intro E hE
    rcases Finset.mem_union.mp hE with h | h
    · exact single E (hM E h).1 (hM E h).2 _ hδ
    · obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp h
      exact single (B n) ((hm n).inter isClosed_closedBall.measurableSet)
        (measure_ne_top_of_subset inter_subset_right (measure_closedBall_lt_top ..).ne) _ hδ
  have approx (n : ℕ) : ∃ E ∈ L, volume (B n ∆ E) < ε/3 := by
    rcases lt_or_ge n N with h | h
    · refine ⟨B n,Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨n,Finset.mem_range.mpr h,rfl⟩),?_⟩
      simpa using hδ
    · obtain ⟨E,hE,hv⟩ := tail n h
      exact ⟨E,Finset.mem_union_left _ hE,hv⟩
  filter_upwards [controls, ball_mem_nhds (0 : Plane) (by norm_num : (0:ℝ)<1)] with v hv hsmall
  intro n
  obtain ⟨E,hE,herr⟩ := approx n
  refine (measure_mono (localize (A n) c v (mem_ball.mp hsmall))).trans_lt ?_
  apply (transfer (B n) E v).trans_lt
  exact (ENNReal.add_lt_add (ENNReal.add_lt_add herr (hv E hE)) herr).trans_eq (by simp)
