import OMAReductions.R_opg_kriesells_conjecture_R1

/-! A reduction to coloring the inclusion-minimal rooted terminal cuts of a
network in which every edge is covered by a tight terminal cut. -/

namespace OMA.R_opg_kriesells_conjecture_R1_H2_R2

open SimpleGraph OMA.S_opg_kriesells_conjecture

/-- The remaining coloring problem. Only the edges of the trimmed network
matter. Each is witnessed by a cut of size exactly 2k. The coloring need
only hit cuts with no strictly smaller separating edge set. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (T : Set V) (r : V) (k : ℕ), 3 ≤ k → r ∈ T →
    ∀ F : Set (Sym2 V),
    let sep := fun S : Set V => r ∈ S ∧ ¬ T ⊆ S
    let cut := fun S : Set V => F ∩ {e | ∃ x ∈ S, ∃ y ∉ S, e = s(x,y)}
    (∀ S, sep S → 2*k ≤ (cut S).ncard) →
    (∀ e ∈ F, ∃ S, sep S ∧ e ∈ cut S ∧ (cut S).ncard = 2*k) →
    ∃ c : Sym2 V → Fin k,
      ∀ S, sep S → (∀ U, sep U → cut U ⊆ cut S → cut U = cut S) →
        ∀ i : Fin k, ∃ e ∈ cut S, c e = i

/-- Path-to-cut inequality for a single pair, with arbitrary multiplicity. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (u v : V) (m : ℕ) (S : Set V),
    u ∈ S → v ∉ S → HasEdgeDisjointPaths G u v m →
      m ≤ (G.edgeSet ∩ {e | ∃ x ∈ S, ∃ y ∉ S, e = s(x,y)}).ncard

/-- In any finite set system an inclusion-minimal subfamily of points
meeting every designated set at least q times is covered by tight sets. -/
theorem trim {α β : Type} [Finite β] (sep : α → Prop) (E : α → Set β)
    (G : Set β) (q : ℕ) (h : ∀ S, sep S → q ≤ (G ∩ E S).ncard) :
    ∃ F ⊆ G, (∀ S, sep S → q ≤ (F ∩ E S).ncard) ∧
      ∀ e ∈ F, ∃ S, sep S ∧ e ∈ F ∩ E S ∧ (F ∩ E S).ncard = q := by
  let good : Set (Set β) := {F | F ⊆ G ∧ ∀ S, sep S → q ≤ (F ∩ E S).ncard}
  have hG : G ∈ good := ⟨Set.Subset.rfl, h⟩
  obtain ⟨F, ⟨hFG, hf⟩, hmin⟩ := Set.exists_min_image good Set.ncard
    (Set.toFinite _) ⟨G, hG⟩
  refine ⟨F, hFG, hf, ?_⟩
  intro e he
  have hbad : F \ {e} ∉ good := fun h' =>
    (Set.ncard_sdiff_singleton_lt_of_mem he).not_ge (hmin _ h')
  have hex : ∃ S, sep S ∧ ((F \ {e}) ∩ E S).ncard < q := by
    by_contra! hh
    exact hbad ⟨fun _ hx => hFG hx.1, hh⟩
  obtain ⟨S, hS, hlt⟩ := hex
  have heq : (F \ {e}) ∩ E S = (F ∩ E S) \ {e} := by ext; simp; tauto
  rw [heq] at hlt
  have hle := hf S hS
  have hin : e ∈ F ∩ E S := by
    by_contra ho
    have he' : (F ∩ E S) \ {e} = F ∩ E S := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨And.left, fun hx => ⟨hx, fun hxe => ho (hxe ▸ hx)⟩⟩
    rw [he'] at hlt
    omega
  have := Set.ncard_sdiff_singleton_add_one hin
  exact ⟨S, hS, hin, by omega⟩

/-- Every separating set contains an inclusion-minimal one. -/
theorem extend_cover {α β γ : Type} [Finite α] [Finite β]
    (sep : α → Prop) (cut : α → Set β) (c : β → γ)
    (h : ∀ S, sep S → (∀ U, sep U → cut U ⊆ cut S → cut U = cut S) →
      ∀ i, ∃ e ∈ cut S, c e = i) (S : α) (hS : sep S) (i : γ) :
    ∃ e ∈ cut S, c e = i := by
  let sides := {R | sep R ∧ cut R ⊆ cut S}
  obtain ⟨R, ⟨hr, hrs⟩, hm⟩ := Set.exists_min_image sides
    (fun U => (cut U).ncard) (Set.toFinite _) ⟨S, hS, Set.Subset.rfl⟩
  have hmin : ∀ U, sep U → cut U ⊆ cut R → cut U = cut R := by
    intro U hu hur
    exact Set.eq_of_subset_of_ncard_le hur (hm U ⟨hu, hur.trans hrs⟩)
  obtain ⟨e, he, hi⟩ := h R hr hmin i
  exact ⟨e, hrs he, hi⟩

/-- Restrict a color to the component of the root. The cut hitting
property prevents any terminal from lying outside this component.
We lift the spanning tree back to the ambient graph on its actual support,
as in the one-tree construction of the parent reduction. -/
theorem one_tree {V : Type} [Fintype V] (G : SimpleGraph V) (T : Set V)
    (r : V) (E : Set (Sym2 V)) (hE : E ⊆ G.edgeSet)
    (hit : ∀ S : Set V, r ∈ S → ¬ T ⊆ S →
      ∃ x ∈ S, ∃ y ∉ S, s(x,y) ∈ E) :
    ∃ H : G.Subgraph, H.coe.IsTree ∧ T ⊆ H.verts ∧ H.edgeSet ⊆ E := by
  let L := fromEdgeSet E
  let C := L.connectedComponentMk r
  have ht : T ⊆ C.supp := by
    by_contra h
    obtain ⟨x, hx, y, hy, he⟩ := hit C.supp ((C.mem_supp_iff r).mpr rfl) h
    have hxy : L.Adj x y := (fromEdgeSet_adj E).mpr ⟨he, fun h' => hy (h' ▸ hx)⟩
    exact hy (C.mem_supp_of_adj_mem_supp hx hxy)
  obtain ⟨B, hB, htree⟩ := C.connected_toSimpleGraph.exists_isTree_le
  have hedge {x y : V} {hx : x ∈ C.supp} {hy : y ∈ C.supp}
      (h : B.Adj ⟨x,hx⟩ ⟨y,hy⟩) : s(x,y) ∈ E :=
    ((fromEdgeSet_adj E).mp (show L.Adj x y from hB h)).1
  let H : G.Subgraph :=
    { verts := C.supp
      Adj := fun x y => ∃ (hx : x ∈ C.supp) (hy : y ∈ C.supp), B.Adj ⟨x,hx⟩ ⟨y,hy⟩
      adj_sub := by
        rintro x y ⟨hx, hy, h⟩
        exact (G.mem_edgeSet).mp (hE (hedge h))
      edge_vert := by
        rintro x y ⟨hx, _, _⟩
        exact hx
      symm := ⟨by
        rintro x y ⟨hx, hy, h⟩
        exact ⟨hy, hx, h.symm⟩⟩ }
  have heq : H.coe = B := by
    ext ⟨x,hx⟩ ⟨y,hy⟩
    constructor
    · rintro ⟨_, _, h⟩
      exact h
    · exact fun h => ⟨hx, hy, h⟩
  refine ⟨H, heq.symm ▸ htree, ht, ?_⟩
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro he
    obtain ⟨hx, hy, h⟩ := Subgraph.mem_edgeSet.mp he
    exact hedge h

theorem main : H1 → H2 → OMA.R_opg_kriesells_conjecture_R1.H2 := by
  intro color bound V _ G T k hk hT hp
  obtain ⟨r, hr⟩ := hT
  let sep := fun S : Set V => r ∈ S ∧ ¬ T ⊆ S
  let E := fun S : Set V => {e : Sym2 V | ∃ x ∈ S, ∃ y ∉ S, e = s(x,y)}
  have hc (S : Set V) (hs : sep S) : 2*k ≤ (G.edgeSet ∩ E S).ncard := by
    obtain ⟨v, hv, hvs⟩ := Set.not_subset.mp hs.2
    exact bound V G r v (2*k) S hs.1 hvs (hp r hr v hv)
  obtain ⟨F, hFG, hbound, htight⟩ := trim sep E G.edgeSet (2*k) hc
  obtain ⟨c, hmin⟩ := color V T r k hk hr F hbound htight
  have hall := extend_cover sep (fun S => F ∩ E S) c hmin
  have trees (i : Fin k) :
      ∃ H : G.Subgraph, H.coe.IsTree ∧ T ⊆ H.verts ∧ H.edgeSet ⊆ F ∩ {e | c e = i} := by
    apply one_tree G T r _ (fun _ he => hFG he.1)
    intro S hrS hmiss
    obtain ⟨e, ⟨hf, x, hx, y, hy, rfl⟩, hi⟩ := hall S ⟨hrS, hmiss⟩ i
    exact ⟨x, hx, y, hy, hf, hi⟩
  choose H htree ht hs using trees
  refine ⟨H, fun i => ⟨htree i, ht i⟩, ?_⟩
  intro i j hne
  apply Set.disjoint_left.mpr
  intro e hi hj
  exact hne ((show c e = i from (hs i hi).2).symm.trans (hs j hj).2)

end OMA.R_opg_kriesells_conjecture_R1_H2_R2
