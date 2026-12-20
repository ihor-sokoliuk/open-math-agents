import OMAReductions.R_opg_kriesells_conjecture_R1_H2_R2

/-! Distinct crossing edges from any family of pairwise edge-disjoint walks. -/

open SimpleGraph OMA.S_opg_kriesells_conjecture

theorem OMA.crosses_on_walk {V : Type} {G : SimpleGraph V} {u v : V} (S : Set V)
    (P : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ e ∈ P.edges, ∃ x ∈ S, ∃ y ∉ S, e = s(x,y) := by
  induction P with
  | nil => exact (hv hu).elim
  | @cons a b c hab p ih =>
    rw [Walk.edges_cons]
    by_cases hb : b ∈ S
    · obtain ⟨e, he, h⟩ := ih hb hv
      exact ⟨e, List.mem_cons_of_mem _ he, h⟩
    · exact ⟨s(a,b), List.mem_cons_self, a, hu, b, hb, rfl⟩

theorem OMA.cut_bound_of_walks {V : Type} [Fintype V] (G : SimpleGraph V)
    {u v : V} {m : ℕ} (S : Set V) (hu : u ∈ S) (hv : v ∉ S)
    (P : Fin m → G.Walk u v)
    (hd : ∀ i j, i ≠ j → List.Disjoint (P i).edges (P j).edges) :
    m ≤ (G.edgeSet ∩ {e | ∃ x ∈ S, ∃ y ∉ S, e = s(x,y)}).ncard := by
  choose f hf hs using fun i => OMA.crosses_on_walk S (P i) hu hv
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hne
    exact List.disjoint_left.mp (hd i j hne) (hf i) (he.symm ▸ hf j)
  have hmem (i : Fin m) (_ : i ∈ (Set.univ : Set (Fin m))) :
      f i ∈ G.edgeSet ∩ {e | ∃ x ∈ S, ∃ y ∉ S, e = s(x,y)} :=
    ⟨(P i).edges_subset_edgeSet (hf i), hs i⟩
  simpa using Set.ncard_le_ncard_of_injOn f hmem hinj.injOn

theorem OMA.solution : OMA.R_opg_kriesells_conjecture_R1_H2_R2.H2 := by
  intro V _ G u v m S hu hv h
  obtain ⟨P, _, hd⟩ := h
  exact OMA.cut_bound_of_walks G S hu hv P hd
