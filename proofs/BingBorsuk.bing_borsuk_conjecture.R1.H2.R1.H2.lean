import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R1_H2_R1

/-!
# Extracting an open chart from a continuous map injective over an open set

Credit: @ihor-sokoliuk
-/

open Topology TopologicalSpace Set Metric

namespace BallChart

/-- Over V, the image of a relatively open piece can be written
as the complement in V of the image of a compact set. -/
lemma restrict_embedding {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [T2Space Y]
    {D B : Set E} {f : E → Y} {V : Set Y}
    (hc : IsCompact D) (hf : ContinuousOn f D) (hv : IsOpen V)
    (hs : V ⊆ f '' D) (hi : InjOn f (D ∩ f ⁻¹' V))
    (hb : IsOpen B) (hsub : B ⊆ D ∩ f ⁻¹' V) :
    IsOpenEmbedding (fun x : B => f x.val) := by
  let g := fun x : B => f x.val
  have hcont : Continuous g :=
    continuousOn_iff_continuous_domRestrict.mp (hf.mono fun _ hx => (hsub hx).1)
  have hinj : Function.Injective g := fun x y he =>
    Subtype.ext (hi (hsub x.property) (hsub y.property) he)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj ?_
  intro A ha
  let C := Subtype.val '' A
  have hop : IsOpen C := hb.isOpenMap_subtype_val A ha
  have he : g '' A = V \ f '' (D \ C) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hvx : g x ∈ V := (hsub x.property).2
      refine ⟨hvx,?_⟩
      rintro ⟨z,⟨hz,hn⟩,he⟩
      have he' : z = x.val := hi ⟨hz,show f z ∈ V from he.symm ▸ hvx⟩ (hsub x.property) he
      exact hn ⟨x,hx,he'.symm⟩
    · rintro ⟨hy,hn⟩
      obtain ⟨z,hz,rfl⟩ := hs hy
      have hzC : z ∈ C := by
        by_contra h
        exact hn ⟨z,⟨hz,h⟩,rfl⟩
      obtain ⟨x,hx,he⟩ := hzC
      exact ⟨x,hx,congrArg f he⟩
  change IsOpen (g '' A)
  rw [he]
  exact hv.sdiff ((hc.diff hop).image_of_continuousOn (hf.mono sdiff_subset)).isClosed

/-- The norm ball of any positive radius has the required model. -/
lemma model {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (r : ℝ) (hr : 0 < r) : Nonempty (ball x r ≃ₜ E) := by
  have h : Nonempty ((OpenPartialHomeomorph.univBall x r).target ≃ₜ
      (OpenPartialHomeomorph.univBall x r).source) :=
    ⟨(OpenPartialHomeomorph.univBall x r).toHomeomorphSourceTarget.symm⟩
  rw [OpenPartialHomeomorph.univBall_target x hr, OpenPartialHomeomorph.univBall_source] at h
  obtain ⟨e⟩ := h
  exact ⟨e.trans (Homeomorph.Set.univ E)⟩

end BallChart

theorem OMA.solution : OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H2_R1.H2 := by
  intro E _ _ Y _ _ D f V hc hd hf hv hn hs hi
  obtain ⟨y,hy⟩ := hn
  obtain ⟨x,hx,rfl⟩ := hs hy
  obtain ⟨O,ho,hxO,hpre⟩ := mem_nhdsWithin.mp ((hf x hx).preimage_mem_nhdsWithin (hv.mem_nhds hy))
  obtain ⟨z,hz⟩ := _root_.mem_closure_iff.mp (hd hx) O ho hxO
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp ((ho.inter isOpen_interior).mem_nhds hz)
  have hsub : ball z r ⊆ D ∩ f ⁻¹' V := by
    intro w hw
    obtain ⟨hwO,hwD⟩ := hrsub hw
    exact ⟨interior_subset hwD,hpre ⟨hwO,interior_subset hwD⟩⟩
  have he := BallChart.restrict_embedding hc hf hv hs hi isOpen_ball hsub
  obtain ⟨e⟩ := BallChart.model z r hr
  refine ⟨_,?_,he.isOpen_range,?_,⟨he.isEmbedding.toHomeomorph.symm.trans e⟩⟩
  · rintro _ ⟨w,rfl⟩
    exact (hsub w.property).2
  · exact ⟨_,⟨⟨z,mem_ball_self hr⟩,rfl⟩⟩

