import OMAReductions.R_wp_volume_conjecture_R2_H3_R1

-- Credit: @ihor-sokoliuk

open Set

/-- Both the finite test family and the common error tolerance vary in
the compact intersection. No enumeration of the coordinates is needed. -/
theorem OMA.solution : OMA.R_wp_volume_conjecture_R2_H3_R1.H1 := by
  classical
  intro ι κ f o hf ho h
  let K : Set (ι → ℝ) := Set.pi univ fun _ => Icc (-1 : ℝ) 1
  have hk : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let A := Finset κ × {ε : ℝ // 0 < ε}
  let a₀ : A := (∅, ⟨1, one_pos⟩)
  let : Nonempty A := ⟨a₀⟩
  let C : A → Set (ι → ℝ) := fun a =>
    K ∩ ({x | o x ≤ a.2.val} ∩ ⋂ k ∈ a.1, {x | f k x ≤ a.2.val})
  have mem (a : A) (x : ι → ℝ) :
      x ∈ C a ↔ x ∈ K ∧ o x ≤ a.2.val ∧ ∀ k ∈ a.1, f k x ≤ a.2.val := by
    simp only [C, mem_inter_iff, mem_ofPred_eq, mem_iInter]
  have closed (a : A) : IsClosed (C a) :=
    hk.isClosed.inter ((isClosed_le ho continuous_const).inter
      (isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_le (hf k) continuous_const))
  have directed : Directed (· ⊇ ·) C := by
    intro a b
    let d : A := (a.1 ∪ b.1, ⟨min a.2.val b.2.val, lt_min a.2.property b.2.property⟩)
    have sub (c : A) (hs : c.1 ⊆ d.1) (he : d.2.val ≤ c.2.val) : C d ⊆ C c := by
      intro x hx
      obtain ⟨hK, hobj, htests⟩ := (mem d x).mp hx
      exact (mem c x).mpr ⟨hK, hobj.trans he, fun k hk => (htests k (hs hk)).trans he⟩
    exact ⟨d, sub a Finset.subset_union_left (min_le_left _ _),
      sub b Finset.subset_union_right (min_le_right _ _)⟩
  have feasible (a : A) : (C a).Nonempty := by
    obtain ⟨x, hx, htests, hobj⟩ := h a.1 a.2.val a.2.property
    exact ⟨x, (mem a x).mpr ⟨fun i _ => abs_le.mp (hx i), hobj, htests⟩⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C directed feasible (fun a => hk.of_isClosed_subset (closed a) inter_subset_left) closed
  have all (a : A) := (mem a x).mp (mem_iInter.mp hx a)
  refine ⟨x, fun i => abs_le.mpr ((all a₀).1 i (mem_univ _)), ?_, ?_⟩
  · intro k
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    exact (all ({k}, ⟨ε, hε⟩)).2.2 k (Finset.mem_singleton_self k)
  · apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    exact (all (∅, ⟨ε, hε⟩)).2.1
