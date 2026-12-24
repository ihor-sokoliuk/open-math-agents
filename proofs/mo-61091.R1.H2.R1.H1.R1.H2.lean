import OMAReductions.R_mo_61091_R1_H2_R1_H1_R1

/-!
# Compactness of the finite square tests with simultaneous quotas

Credit: @ihor-sokoliuk
Source: https://mathoverflow.net/questions/61091
Parent: https://github.com/lefttosolve2/open-math-agents/pull/266138

Use the Rado selection lemma on Boolean functions on the disjoint union
of quota indices and group labels. Tests freeze both the vertices and all
differences occurring in a square. A quota freezes a finite set of labels
and a marker forcing the finite solution to respect that quota.
-/

theorem OMA.solution : OMA.R_mo_61091_R1_H2_R1_H1_R1.H2 := by
  classical
  intro G _ _ C L localTest
  choose T quota bound using localTest
  let level : ℕ ⊕ G → ℕ := Sum.elim id (fun _ => 0)
  let selection (D : Finset (ℕ ⊕ G)) := T (D.sup level) D.toRight
  let color (D : Finset (ℕ ⊕ G)) : ℕ ⊕ G → Bool :=
    Sum.elim (fun _ => false) (fun x => decide (x ∈ selection D))
  obtain ⟨χ, agree⟩ := Finset.rado_selection (β := fun _ => Bool) color
  let S : Set G := {x | χ (.inr x) = true}
  have agrees_on (D : Finset (ℕ ⊕ G)) (x : G)
      (he : χ (.inr x) = color D (.inr x)) : x ∈ S ↔ x ∈ selection D := by
    change χ (.inr x) = true ↔ _
    rw [he]
    simp [color]
  refine ⟨S, ?_, ?_⟩
  · intro finite
    let i := finite.toFinset.card + 1
    let A : Finset (ℕ ⊕ G) := insert (.inl i) ((C i).image Sum.inr)
    obtain ⟨D, sub, h⟩ := agree A
    have le : i ≤ D.sup level := Finset.le_sup (f := level) (sub (Finset.mem_insert_self _ _))
    have size : i ≤ (C i ∩ selection D).card := quota _ _ i le
    have incl : C i ∩ selection D ⊆ finite.toFinset := by
      intro x hx
      obtain ⟨hc, ht⟩ := Finset.mem_inter.mp hx
      have hx' : Sum.inr x ∈ A :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem Sum.inr hc)
      exact finite.mem_toFinset.mpr ((agrees_on D x (h _ hx')).mpr ht)
    exact Nat.not_succ_le_self _ (size.trans (Finset.card_le_card incl))
  intro F
  let diff : G × G → G := fun y => y.1⁻¹ * y.2
  let E := F ∪ (F ×ˢ F).image diff
  let A : Finset (ℕ ⊕ G) := E.image Sum.inr
  obtain ⟨D, sub, h⟩ := agree A
  have hF : F ⊆ D.toRight := by
    intro x hx
    exact Finset.mem_toRight.mpr
      (sub (Finset.mem_image_of_mem Sum.inr (Finset.mem_union_left _ hx)))
  have same (s t : G) (hs : s ∈ F) (ht : t ∈ F) :
      s⁻¹ * t ∈ S ↔ s⁻¹ * t ∈ (selection D : Set G) := by
    have hm : s⁻¹ * t ∈ E :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(s, t), Finset.mem_product.mpr ⟨hs, ht⟩, rfl⟩)
    exact agrees_on D _ (h _ (Finset.mem_image_of_mem Sum.inr hm))
  convert bound (D.sup level) D.toRight F hF using 1
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  change S.indicator _ (s⁻¹ * t) = (selection D : Set G).indicator _ (s⁻¹ * t)
  rw [Set.indicator_apply, Set.indicator_apply]
  simp only [same s t hs ht]

