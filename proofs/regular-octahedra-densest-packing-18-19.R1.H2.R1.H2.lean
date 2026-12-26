import OMAReductions.R_regular_octahedra_densest_packing_18_19_R1_H2_R1

/-! # Real-radius center counting for congruent octahedra

Use the octahedron and isometry model of @nlhoahiep and the convexity proof
in the parent reduction. No orientation restriction is used. -/
open OMA.S_regular_octahedra_densest_packing_18_19 MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace OctaCenters

private abbrev Iso := E3 ≃ᵢ E3
private abbrev window (F : Set Iso) (r : ℝ) := {f : Iso | f ∈ F ∧ f 0 ∈ ball 0 r}
private noncomputable abbrev covered (F : Set Iso) := ⋃ f ∈ F, f '' octahedron
private noncomputable abbrev weight (F : Set Iso) (r : ℝ) :=
  ((window F r).ncard : ℝ≥0∞)*volume octahedron
private noncomputable abbrev part (F : Set Iso) (r : ℝ) := volume (ball (0 : E3) r ∩ covered F)
private noncomputable abbrev V (r : ℝ) := volume (ball (0 : E3) r)

private lemma innerBall : ball (0 : E3) (1/3:ℝ) ⊆ interior octahedron := by
  apply interior_maximal _ isOpen_ball
  intro p hp
  have hn := mem_ball_zero_iff.mp hp
  have bound (i : Fin 3) : |p i| ≤ ‖p‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i
  change |p 0|+|p 1|+|p 2| ≤ 1
  linarith [bound 0,bound 1,bound 2]

private lemma outerBall {p : E3} (hp : p∈octahedron) : ‖p‖ ≤ 1 := by
  change |p 0|+|p 1|+|p 2| ≤ 1 at hp
  have sqn := EuclideanSpace.real_norm_sq_eq p
  rw [Fin.sum_univ_three] at sqn
  have b0 := abs_nonneg (p 0)
  have b1 := abs_nonneg (p 1)
  have b2 := abs_nonneg (p 2)
  have h := mul_self_le_mul_self (by positivity : 0 ≤ |p 0|+|p 1|+|p 2|) hp
  nlinarith [sq_abs (p 0),sq_abs (p 1),sq_abs (p 2),
    mul_nonneg b0 b1,mul_nonneg b1 b2,mul_nonneg b0 b2]

private lemma smallCopy (f : Iso) {x : E3} (h : dist x (f 0) < 1/3) :
    x ∈ interior (f '' octahedron) := by
  apply f.toHomeomorph.isOpenMap.image_interior_subset
  refine ⟨f.symm x,innerBall ?_,f.apply_symm_apply _⟩
  change dist (f.symm x) 0 < 1/3
  rw [← f.dist_eq (f.symm x) 0, f.apply_symm_apply]
  exact h

private lemma separate {F : Set Iso} (hp : IsPacking F) {f g : Iso}
    (hf : f∈F) (hg : g∈F) (hne : f≠g) : (1:ℝ)/3 ≤ dist (f 0) (g 0) := by
  by_contra! h
  exact Set.disjoint_left.mp (hp f hf g hg hne)
    (smallCopy f (x:=f 0) (by simp)) (smallCopy g h)

private lemma finiteWindow {F : Set Iso} (hp : IsPacking F) (r : ℝ) : (window F r).Finite := by
  let center : Iso → E3 := fun f => f 0
  let A := center '' window F r
  have bounded : A ⊆ closedBall 0 r := by
    rintro _ ⟨f,hf,rfl⟩
    exact ball_subset_closedBall hf.2
  have total := (isCompact_closedBall (0 : E3) r).totallyBounded.subset bounded
  obtain ⟨T,hTA,hfin,cover⟩ := Metric.finite_approx_of_totallyBounded total (1/3) (by norm_num)
  have sub : A⊆T := by
    rintro x hx
    obtain ⟨f,hf,rfl⟩ := hx
    obtain ⟨y,hy,distlt⟩ := Set.mem_iUnion₂.mp (cover ⟨f,hf,rfl⟩)
    obtain ⟨g,hg,rfl⟩ := hTA hy
    by_cases eq : f=g
    · simpa [eq] using hy
    · exact False.elim ((not_lt_of_ge (separate hp hf.1 hg.1 eq)) distlt)
  apply (hfin.subset sub).of_finite_image
  intro f hf g hg eq
  by_contra ne
  have sep := separate hp hf.1 hg.1 ne
  change f 0=g 0 at eq
  rw [eq,dist_self] at sep
  norm_num at sep

private lemma boundary : volume (frontier octahedron)=0 :=
  OMA.R_regular_octahedra_densest_packing_18_19_R1.octahedron_convex.addHaar_frontier volume

private lemma sameVol (f : Iso) (S : Set E3) : volume (f '' S)=volume S := by
  rw [←EuclideanSpace.euclideanHausdorffMeasure_eq_volume 3]
  exact f.isometry.euclideanHausdorffMeasure_image S

private lemma innerVol (f : Iso) : volume (interior (f '' octahedron))=volume octahedron := by
  have eq : f '' interior octahedron = interior (f '' octahedron) :=
    f.toHomeomorph.image_interior _
  rw [←eq,sameVol,measure_interior_of_null_frontier boundary]

private lemma radius {f : Iso} {p : E3} (h : p ∈ f '' octahedron) : dist p (f 0) ≤ 1 := by
  obtain ⟨x,hx,rfl⟩ := h
  rw [f.dist_eq,dist_zero_right]
  exact outerBall hx

private lemma sandwiches {F : Set Iso} (hp : IsPacking F) (r : ℝ) :
    weight F r ≤ part F (r+1) ∧ part F r ≤ weight F (r+1) := by
  classical
  let s := (finiteWindow hp r).toFinset
  let t := (finiteWindow hp (r+1)).toFinset
  have hs {f : Iso} : f∈s ↔ f∈window F r := Set.Finite.mem_toFinset _
  have ht {f : Iso} : f∈t ↔ f∈window F (r+1) := Set.Finite.mem_toFinset _
  have sep : Set.PairwiseDisjoint (↑s : Set Iso) (fun f => interior (f '' octahedron)) :=
    fun _ hf _ hg ne => hp _ (hs.mp hf).1 _ (hs.mp hg).1 ne
  constructor
  · have sub : (⋃ f ∈ s, interior (f '' octahedron)) ⊆ ball 0 (r+1) ∩ covered F := by
      intro p h
      obtain ⟨f,hf,mem⟩ := Set.mem_iUnion₂.mp h
      have near := radius (interior_subset mem)
      have cen := (hs.mp hf).2
      change dist (f 0) 0 < r at cen
      refine ⟨?_,Set.mem_iUnion₂.mpr ⟨f,(hs.mp hf).1,interior_subset mem⟩⟩
      change dist p 0 < r+1
      linarith [dist_triangle p (f 0) 0]
    have lower := measure_mono (μ:=volume) sub
    rw [measure_biUnion_finset sep (fun _ _ => isOpen_interior.measurableSet)] at lower
    simpa [weight,Set.ncard_eq_toFinset_card _ (finiteWindow hp r),s,innerVol] using lower
  · have sub : ball 0 r ∩ covered F ⊆ ⋃ f ∈ t, f '' octahedron := by
      intro p h
      obtain ⟨f,hf,mem⟩ := Set.mem_iUnion₂.mp h.2
      apply Set.mem_iUnion₂.mpr
      refine ⟨f,ht.mpr ⟨hf,?_⟩,mem⟩
      have near := radius mem
      have inball : dist p 0<r := h.1
      change dist (f 0) 0 < r+1
      rw [dist_comm] at near
      linarith [dist_triangle (f 0) p 0]
    have upper := (measure_mono (μ:=volume) sub).trans
      (measure_biUnion_finset_le t (fun f => f '' octahedron))
    simpa [weight,Set.ncard_eq_toFinset_card _ (finiteWindow hp (r+1)),t,sameVol] using upper

private noncomputable def factor (r : ℝ) : ℝ≥0∞ := (ENNReal.ofReal (1+r⁻¹))^3

private lemma normalize (A B : ℝ → ℝ≥0∞) (h : ∀ r, A r ≤ B (r+1)) :
    limsup (fun r => A r / V r) atTop ≤ limsup (fun r => B r / V r) atTop := by
  let u := fun r => B (r+1)/V (r+1)
  have limit : Tendsto factor atTop (𝓝 1) := by
    have hreal : Tendsto (fun r : ℝ => 1+r⁻¹) atTop (𝓝 (1+0)) :=
      tendsto_const_nhds.add tendsto_inv_atTop_zero
    change Tendsto (fun r : ℝ => ENNReal.ofReal (1+r⁻¹)^3) atTop (𝓝 1)
    simpa [Function.comp_def] using ((ENNReal.continuous_pow 3).tendsto _).comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal)
  have fl : limsup factor atTop=1 := limit.limsup_eq
  have shift : limsup u atTop = limsup (fun r => B r / V r) atTop := by
    change limsSup (map ((fun r => B r/V r) ∘ (fun r : ℝ => r+1)) atTop) = _
    rw [←map_map,map_add_atTop_eq]
    rfl
  have step : (fun r => A r/V r) ≤ᶠ[atTop] u*factor := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have pos (x : ℝ) (hx : 0<x) : V x ≠ 0 := by
      rw [V,EuclideanSpace.volume_ball_fin_three]
      positivity
    have fin (x : ℝ) : V x ≠ ⊤ := by
      rw [V,EuclideanSpace.volume_ball_fin_three]
      finiteness
    have scale : V (r+1) = factor r * V r := by
      have eq : ENNReal.ofReal (r+1) = ENNReal.ofReal (1+r⁻¹)*ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1+r⁻¹)]
        congr 1
        field_simp
      simp only [V, EuclideanSpace.volume_ball_fin_three, factor, eq, mul_pow,mul_assoc]
    have res : (u r*factor r) * V r = B (r+1) := by
      rw [mul_assoc,←scale]
      exact ENNReal.div_mul_cancel (pos _ (by linarith)) (fin _)
    calc A r / V r ≤ B (r+1)/V r := ENNReal.div_le_div_right (h r) _
         _ = (u*factor) r := by
           rw [←res, ENNReal.mul_div_cancel_right (pos _ hr) (fin _)]
           rfl
  have hi := ENNReal.limsup_mul_le' (u:=u) (v:=factor) (f:=atTop)
    (Or.inr (by rw [fl]; simp)) (Or.inr (by rw [fl]; simp))
  rw [fl,mul_one,shift] at hi
  exact (limsup_le_limsup step).trans hi

end OctaCenters

theorem OMA.solution : OMA.R_regular_octahedra_densest_packing_18_19_R1_H2_R1.H2 := by
  intro F hp
  refine ⟨fun _ hf _ hg ne => OctaCenters.separate hp hf hg ne,OctaCenters.finiteWindow hp,
    OctaCenters.boundary,OctaCenters.sandwiches hp,?_⟩
  exact le_antisymm
    (OctaCenters.normalize _ _ fun r => (OctaCenters.sandwiches hp r).2)
    (OctaCenters.normalize _ _ fun r => (OctaCenters.sandwiches hp r).1)
