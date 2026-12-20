import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R2

/-!
# Two active neighbors forced by a cycle

Credit: @ihor-sokoliuk

Take the image of a cycle graph. Vertices on the independent side see only members
of the other side in this image, so each such neighbor is shared.
-/

open SimpleGraph

namespace CycleCore

lemma cycle_set {V : Type} [DecidableEq V] {G : SimpleGraph V} {F : Finset V}
    (h : ¬ (G.induce (F : Set V)).IsAcyclic) :
    ∃ C ⊆ F, C.Nonempty ∧
      ∀ v ∈ C, ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ G.Adj v x ∧ G.Adj v y := by
  rw [isAcyclic_iff_free_cycleGraph] at h
  push Not at h
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨f⟩ := h
  let g (i : Fin (m + 3)) := (f.toHom i).val
  have inj : Function.Injective g := fun _ _ he => f.injective (Subtype.ext he)
  have mem (i) : g i ∈ Finset.univ.image g := Finset.mem_image_of_mem g (Finset.mem_univ i)
  refine ⟨Finset.univ.image g, ?_, ⟨g 0, mem 0⟩, ?_⟩
  · intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (f.toHom i).property
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  have hi : 1 < ((cycleGraph (m + 3)).neighborFinset i).card := by
    rw [card_neighborFinset_eq_degree, cycleGraph_degree_three_le]
    decide
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hi
  exact ⟨g j, mem j, g k, mem k, inj.ne hjk,
    f.toHom.map_rel' ((mem_neighborFinset _ _ _).mp hj),
    f.toHom.map_rel' ((mem_neighborFinset _ _ _).mp hk)⟩

end CycleCore

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R2.H3 := by
  intro V _ G A S _ hA h
  obtain ⟨C, hC, ⟨z, hz⟩, deg⟩ := CycleCore.cycle_set h
  let T := C ∩ S
  have cross {x y : V} (hx : x ∈ A) (hy : y ∈ C) (e : G.Adj x y) : y ∈ T :=
    Finset.mem_inter.mpr ⟨hy, (Finset.mem_union.mp (hC hy)).resolve_left (fun ha => hA x hx y ha e)⟩
  have ne : T.Nonempty := by
    rcases Finset.mem_union.mp (hC hz) with ha | hs
    · obtain ⟨x, hx, _, _, _, e, _⟩ := deg z hz
      exact ⟨x, cross ha hx e⟩
    exact ⟨z, Finset.mem_inter.mpr ⟨hz, hs⟩⟩
  have active {v x : V} (hx : x ∈ C) (e : G.Adj v x) :
      G.Adj v x ∧ (x ∈ T ∨ x ∈ A ∧ ∃ w ∈ T, w ≠ v ∧ G.Adj w x) := by
    refine ⟨e, ?_⟩
    rcases Finset.mem_union.mp (hC hx) with ha | hs
    · obtain ⟨y, hy, z', hz', hyz, ey, ez⟩ := deg x hx
      refine Or.inr ⟨ha, ?_⟩
      by_cases hyv : y = v
      · exact ⟨z', cross ha hz' ez, hyv ▸ hyz.symm, ez.symm⟩
      exact ⟨y, cross ha hy ey, hyv, ey.symm⟩
    exact Or.inl (Finset.mem_inter.mpr ⟨hx, hs⟩)
  refine ⟨T, Finset.inter_subset_right, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := ne
    obtain ⟨x, hx, _, _, _, e, _⟩ := deg v (Finset.mem_inter.mp hv).1
    apply Finset.one_lt_card.mpr
    rcases (active hx e).2 with ht | ⟨_, w, hw, hwv, _⟩
    · exact ⟨v, hv, x, ht, e.ne⟩
    exact ⟨w, hw, v, hv, hwv⟩
  intro v hv
  obtain ⟨x, hx, y, hy, hxy, ex, ey⟩ := deg v (Finset.mem_inter.mp hv).1
  exact ⟨x, y, hxy, active hx ex, active hy ey⟩

