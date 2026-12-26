import OMAReductions.R_mo_219860_R1

-- Credit: @ihor-sokoliuk

/-! # Finite tests for compact families of disk bisections

Fix a schedule of finite covers of enlarged disks, one cover for each
center and accuracy. Each finite prefix must admit an exact bisection
whose total minority area in the prescribed cells is small. The covers
need not be disjoint. They are fixed before choosing any prefix witnesses. -/

open Metric Set Filter MeasureTheory
open scoped Topology ENNReal symmDiff
open OMA.S_mo_219860 (Plane)

namespace OMA.R_mo_219860_R1_H1_R1

/-- Local approximation by finitely many representatives at each accuracy
suffices, even if an initial segment is left uncontrolled. -/
def H1 : Prop :=
  ∀ (c : Plane) (A : ℕ → Set Plane), (∀ n, MeasurableSet (A n)) →
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ (M : Finset (Set Plane)) (N : ℕ),
      (∀ E ∈ M, MeasurableSet E ∧ volume E ≠ ∞) ∧
      ∀ n ≥ N, ∃ E ∈ M, volume ((A n ∩ closedBall c 2) ∆ E) < ε) →
    ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ v : Plane in 𝓝 0, ∀ n,
      volume ((A n ∆ ((fun x => x + v) ⁻¹' A n)) ∩ closedBall c 1) < ε

/-- At each finite stage only finitely many tests are imposed.
The accuracy at index j is 1/j, with index zero imposing no restriction. -/
def H2 : Prop :=
  ∃ (d : ℕ → Plane) (C : ℕ → ℕ → Finset (Set Plane)), DenseRange d ∧
    (∀ k j, (∀ E ∈ C k j, MeasurableSet E ∧ E ⊆ closedBall (d k) 2) ∧
      ∀ x ∈ closedBall (d k) 2, ∃ E ∈ C k j, x ∈ E) ∧
    ∀ n : ℕ, ∃ A : Set Plane, MeasurableSet A ∧
      (∀ k ≤ n, volume (A ∩ closedBall (d k) 1) = volume (closedBall (d k) 1) / 2) ∧
      ∀ k ≤ n, ∀ j ≤ n, (∑ E ∈ C k j, min (volume (E ∩ A)) (volume (E \ A))) ≤
        (j : ℝ≥0∞)⁻¹

lemma majority (C : Finset (Set Plane)) (W A : Set Plane)
    (hs : ∀ E ∈ C, E ⊆ W) (hc : ∀ x ∈ W, ∃ E ∈ C, x ∈ E) :
    ∃ D ⊆ C, volume ((A ∩ W) ∆ (⋃ E ∈ D, E)) ≤
      ∑ E ∈ C, min (volume (E ∩ A)) (volume (E \ A)) := by
  classical
  let D := C.filter fun E => volume (E \ A) < volume (E ∩ A)
  let err := fun E : Set Plane =>
    if volume (E \ A) < volume (E ∩ A) then E \ A else E ∩ A
  have sub : (A ∩ W) ∆ (⋃ E ∈ D, E) ⊆ ⋃ E ∈ C, err E := by
    intro x hx
    rcases hx with ⟨⟨ha,hw⟩,hn⟩ | ⟨h,hn⟩
    · obtain ⟨E,he,hx⟩ := hc x hw
      have no : ¬ volume (E \ A) < volume (E ∩ A) := fun h =>
        hn (mem_iUnion₂.mpr ⟨E,Finset.mem_filter.mpr ⟨he,h⟩,hx⟩)
      refine mem_iUnion₂.mpr ⟨E,he,?_⟩
      rw [show err E = E ∩ A from if_neg no]
      exact ⟨hx,ha⟩
    · obtain ⟨E,he,hx⟩ := mem_iUnion₂.mp h
      obtain ⟨he,hlt⟩ := Finset.mem_filter.mp he
      refine mem_iUnion₂.mpr ⟨E,he,?_⟩
      rw [show err E = E \ A from if_pos hlt]
      exact ⟨hx,fun ha => hn ⟨ha,hs E he hx⟩⟩
  refine ⟨D,Finset.filter_subset _ _,(measure_mono sub).trans ?_⟩
  apply (measure_biUnion_finset_le C err).trans
  apply Finset.sum_le_sum
  intro E _
  unfold err
  split
  · rename_i h
    exact le_min h.le le_rfl
  · rename_i h
    exact le_min le_rfl (le_of_not_gt h)

theorem main : H1 → H2 → OMA.R_mo_219860_R1.H1 := by
  classical
  rintro criterion ⟨d,C,hd,cells,prefixes⟩
  choose A hm hv herr using prefixes
  refine ⟨d,A,hd,hm,hv,?_⟩
  intro k
  apply criterion (d k) A hm
  intro ε hε
  obtain ⟨j,hj⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  obtain ⟨sets,cover⟩ := cells k j
  let B := fun D : Finset (Set Plane) => ⋃ E ∈ D, E
  refine ⟨(C k j).powerset.image B,max k j,?_,?_⟩
  · intro E he
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp he
    have sub := Finset.mem_powerset.mp hD
    refine ⟨MeasurableSet.biUnion D.countable_toSet (fun F hf => (sets F (sub hf)).1),?_⟩
    have bound : B D ⊆ closedBall (d k) 2 := by
      intro x hx
      obtain ⟨F,hf,hx⟩ := mem_iUnion₂.mp hx
      exact (sets F (sub hf)).2 hx
    exact measure_ne_top_of_subset bound (measure_closedBall_lt_top ..).ne
  · intro n hn
    obtain ⟨D,hD,h⟩ := majority (C k j) _ (A n) (fun E he => (sets E he).2) cover
    exact ⟨B D,Finset.mem_image.mpr ⟨D,Finset.mem_powerset.mpr hD,rfl⟩,
      (h.trans (herr n k (by omega) j (by omega))).trans_lt hj⟩

/-- A global measurable bisector gives a zero-error cover at every scale. -/
theorem of_global (d : ℕ → Plane) (hd : DenseRange d) (A : Set Plane)
    (hm : MeasurableSet A)
    (hv : ∀ k, volume (A ∩ closedBall (d k) 1) = volume (closedBall (d k) 1) / 2) :
    H2 := by
  classical
  let W := fun k => closedBall (d k) 2
  let C := fun k => ({W k ∩ A, W k \ A} : Finset (Set Plane))
  refine ⟨d,fun k _ => C k,hd,?_,?_⟩
  · intro k _
    have hw : MeasurableSet (W k) := isClosed_closedBall.measurableSet
    constructor
    · intro E he
      simp only [C,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact ⟨hw.inter hm,inter_subset_left⟩
      · exact ⟨hw.diff hm,sdiff_subset⟩
    · intro x hx
      by_cases h : x ∈ A
      · exact ⟨W k ∩ A,by simp [C],hx,h⟩
      · exact ⟨W k \ A,by simp [C],hx,h⟩
  · intro n
    refine ⟨A,hm,fun k _ => hv k,?_⟩
    intro k _ j _
    have zero : ∀ E ∈ C k, min (volume (E ∩ A)) (volume (E \ A)) = 0 := by
      intro E he
      simp only [C,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · have h : (W k ∩ A) \ A = ∅ := by ext x; simp only [Set.mem_sdiff, mem_inter_iff, notMem_empty]; tauto
        simp [h]
      · have h : (W k \ A) ∩ A = ∅ := by ext x; simp only [Set.mem_sdiff, mem_inter_iff, notMem_empty]; tauto
        simp [h]
    rw [Finset.sum_eq_zero zero]
    exact bot_le

/-- The separately stated compactness result of the parent gives the converse. -/
theorem necessary (compactness : OMA.R_mo_219860_R1.H2)
    (h : OMA.R_mo_219860_R1.H1) : H2 := by
  obtain ⟨A,_,ha,_,_,_,hv⟩ := OMA.R_mo_219860_R1.main h compactness
  obtain ⟨d,_,hd,_⟩ := h
  obtain ⟨B,hB,he⟩ := ha
  refine of_global d hd B hB ?_
  intro k
  exact (measure_congr (ae_eq_set_inter he.symm (ae_eq_refl _))).trans (hv (d k)).1

end OMA.R_mo_219860_R1_H1_R1
