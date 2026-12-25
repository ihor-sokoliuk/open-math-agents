import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R1
import Mathlib

/-!
# Euclidean charts from countably many compact images

Credit: @ihor-sokoliuk

H1 only asks for nonmeagre coverage by images of points of local
injectivity in closed balls. There may be several preimages of every
covered point. The companion H2 extracts charts for compact
domains with dense interior, in a Hausdorff space without any Baire assumption.
-/

open Set Topology TopologicalSpace Metric

namespace OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H2_R1

/-- Nonmeagre coverage by the images of points at which the maps are
locally injective on their closed balls, including boundary points. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ (Y : Type) [TopologicalSpace Y] [ConnectedSpace Y] [MetrizableSpace Y]
      [HomogeneousSpace Y] [IsAbsoluteNeighborhoodRetract Y],
      HasLebesgueCoveringDimensionEq Y n →
      ∃ f : ℕ → (Fin n → ℝ) → Y,
        (∀ i, ContinuousOn (f i) (closedBall 0 1)) ∧
        ¬ IsMeagre (⋃ i, f i '' {x ∈ closedBall 0 1 |
          ∃ V, IsOpen V ∧ x ∈ V ∧ InjOn (f i) (closedBall 0 1 ∩ V)})

/-- Extract an open chart in the specified target region. -/
def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] (D : Set E) (f : E → Y) (V : Set Y),
    IsCompact D → D ⊆ closure (interior D) → ContinuousOn f D →
    IsOpen V → V.Nonempty → V ⊆ f '' D → InjOn f (D ∩ f ⁻¹' V) →
    ∃ U ⊆ V, IsOpen U ∧ U.Nonempty ∧ Nonempty (U ≃ₜ E)


/-- Closing up the interior part of an open patch retains all the points
of the patch in D, even if they are boundary points of D. -/
lemma patch_closure {E : Type} [TopologicalSpace E] {D V : Set E}
    (hd : D ⊆ closure (interior D)) (hv : IsOpen V) :
    D ∩ V ⊆ closure (interior D ∩ V) := by
  rintro x ⟨hx,hv'⟩
  apply _root_.mem_closure_iff.mpr
  intro O ho hxO
  obtain ⟨z,⟨hzO,hzV⟩,hzD⟩ := _root_.mem_closure_iff.mp (hd hx) (O ∩ V)
    (ho.inter hv) ⟨hxO,hv'⟩
  exact ⟨z,hzO,hzD,hzV⟩

/-- Countably many compact patches suffice to detect nonmeagreness
of the image of the points of local injectivity. -/
lemma compact_patch {E Y : Type} [MetricSpace E] [SecondCountableTopology E]
    [TopologicalSpace Y] [T2Space Y] {D S : Set E} (f : E → Y)
    (hc : IsCompact D) (hd : D ⊆ closure (interior D)) (hf : ContinuousOn f D)
    (hs : S ⊆ D) (hi : ∀ x ∈ S, ∃ V, IsOpen V ∧ x ∈ V ∧ InjOn f (D ∩ V))
    (hn : ¬ IsMeagre (f '' S)) :
    ∃ K ⊆ D, IsCompact K ∧ K ⊆ closure (interior K) ∧ InjOn f K ∧
      (interior (f '' K)).Nonempty := by
  have localize (x : S) :
      ∃ V : Set E, IsOpen V ∧ x.val ∈ V ∧ InjOn f (D ∩ closure V) := by
    obtain ⟨U,hu,hx,hfu⟩ := hi _ x.property
    obtain ⟨C,hc',hclosed,hsub⟩ := exists_mem_nhds_isClosed_subset (hu.mem_nhds hx)
    refine ⟨interior C,isOpen_interior,mem_interior_iff_mem_nhds.mpr hc',hfu.mono ?_⟩
    exact inter_subset_inter (Subset.refl _) ((closure_minimal interior_subset hclosed).trans hsub)
  choose V ho hm hinj using localize
  obtain ⟨T,ht,he⟩ := TopologicalSpace.isOpen_iUnion_countable V ho
  let K := fun x : S => closure (interior D ∩ V x)
  have hKD (x : S) : K x ⊆ D :=
    closure_minimal (inter_subset_left.trans interior_subset) hc.isClosed
  have hcov : f '' S ⊆ ⋃ x ∈ T, f '' K x := by
    rintro _ ⟨x,hx,rfl⟩
    have hxV : x ∈ ⋃ y ∈ T, V y := by
      rw [he]
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,hm ⟨x,hx⟩⟩
    obtain ⟨y,hyt,hyx⟩ := mem_iUnion₂.mp hxV
    exact mem_iUnion₂.mpr ⟨y,hyt,x,patch_closure hd (ho y) ⟨hs hx,hyx⟩,rfl⟩
  by_contra h
  apply hn
  refine IsMeagre.mono hcov (isMeagre_biUnion ht fun x _ => ?_)
  have hcomp : IsCompact (K x) := hc.of_isClosed_subset isClosed_closure (hKD x)
  have hr : K x ⊆ closure (interior (K x)) :=
    closure_mono (interior_maximal subset_closure (isOpen_interior.inter (ho x)))
  have hi' : InjOn f (K x) :=
    (hinj x).mono (subset_inter (hKD x) (closure_mono inter_subset_right))
  apply IsNowhereDense.isMeagre
  unfold IsNowhereDense
  rw [(hcomp.image_of_continuousOn (hf.mono (hKD x))).isClosed.closure_eq]
  by_contra hne
  exact h ⟨K x,hKD x,hcomp,hr,hi',nonempty_iff_ne_empty.mpr hne⟩

/-- No Baire-space hypothesis on Y is needed. The pullback of a meagre
set under a continuous open map is meagre in the model space. -/
lemma image_nonmeagre {n : ℕ} {Y : Type} [TopologicalSpace Y]
    (f : (Fin n → ℝ) → Y) (hf : Continuous f) (ho : IsOpenMap f) :
    ¬ IsMeagre (f '' closedBall 0 1) := by
  intro hm
  have h := IsMeagre.preimage_of_isOpenMap hf ho hm
  apply not_isMeagre_of_isOpen (s := ball (0 : Fin n → ℝ) 1) isOpen_ball
    ⟨0,mem_ball_self zero_lt_one⟩
  apply h.mono
  intro x hx
  exact mem_preimage.mpr ⟨x,ball_subset_closedBall hx,rfl⟩

/-- One chart supplies a constant sequence of globally injective maps. -/
lemma necessary : OMA.R_BingBorsuk_bing_borsuk_conjecture_R1.H2 → H1 := by
  intro chart n hn Y _ _ _ _ _ hdim
  obtain ⟨U,ho,_,⟨e⟩⟩ := chart n hn Y hdim
  let g : (Fin n → ℝ) → Y := fun x => (e.symm x).val
  have hc : Continuous g := continuous_subtype_val.comp e.symm.continuous
  have hg : IsOpenMap g := ho.isOpenMap_subtype_val.comp e.symm.isOpenMap
  have hi : Function.Injective g := Subtype.val_injective.comp e.symm.injective
  refine ⟨fun _ => g,fun _ => hc.continuousOn,?_⟩
  intro hm
  apply image_nonmeagre g hc hg
  apply hm.mono
  rintro y ⟨x,hx,rfl⟩
  exact mem_iUnion.mpr ⟨0,x,⟨hx,univ,isOpen_univ,mem_univ x,hi.injOn⟩,rfl⟩

/-- In particular, a nonmeagre union of ordinary embedded closed balls
always meets the local injectivity criterion. -/
lemma globally_injective {n : ℕ} {Y : Type} [TopologicalSpace Y]
    (f : ℕ → (Fin n → ℝ) → Y)
    (hi : ∀ i, InjOn (f i) (closedBall 0 1))
    (hn : ¬ IsMeagre (⋃ i, f i '' closedBall 0 1)) :
    ¬ IsMeagre (⋃ i, f i '' {x ∈ closedBall 0 1 |
      ∃ V, IsOpen V ∧ x ∈ V ∧ InjOn (f i) (closedBall 0 1 ∩ V)}) := by
  intro hm
  apply hn
  apply hm.mono
  apply iUnion_mono
  intro i
  refine image_mono fun x hx => ?_
  exact ⟨hx,univ,isOpen_univ,mem_univ x,(hi i).mono inter_subset_left⟩

/-- The closure of the open unit ball is the closed unit ball.
Compactness supplies closed images in the metrizable target. -/
theorem main : H1 → H2 → OMA.R_BingBorsuk_bing_borsuk_conjecture_R1.H2 := by
  intro cover extract n hn Y _ _ _ _ _ hdim
  obtain ⟨f,hf,hlarge⟩ := cover n hn Y hdim
  let D := closedBall (0 : Fin n → ℝ) 1
  have hc : IsCompact D := isCompact_closedBall _ _
  have hd : D ⊆ closure (interior D) := by
    have h : ball (0 : Fin n → ℝ) 1 ⊆ interior D :=
      interior_maximal ball_subset_closedBall isOpen_ball
    have h' := closure_mono h
    rwa [closure_ball _ one_ne_zero] at h'
  let S := fun i => {x ∈ D | ∃ V, IsOpen V ∧ x ∈ V ∧ InjOn (f i) (D ∩ V)}
  have hh : ∃ i, ¬ IsMeagre (f i '' S i) := by
    by_contra! h
    exact hlarge (isMeagre_iUnion h)
  obtain ⟨i,hi⟩ := hh
  obtain ⟨K,hK,hc',hd',hinj,hnon⟩ := compact_patch (f i) hc hd (hf i)
    (show S i ⊆ D from fun _ hx => hx.1) (fun _ hx => hx.2) hi
  obtain ⟨U,_,hu,hne,he⟩ := extract (Fin n → ℝ) Y K (f i) (interior (f i '' K))
    hc' hd' ((hf i).mono hK) isOpen_interior hnon interior_subset
    (hinj.mono inter_subset_left)
  exact ⟨U,hu,hne,he⟩

lemma equivalence (h : H2) : OMA.R_BingBorsuk_bing_borsuk_conjecture_R1.H2 ↔ H1 :=
  ⟨necessary, fun c => main c h⟩

end OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H2_R1

