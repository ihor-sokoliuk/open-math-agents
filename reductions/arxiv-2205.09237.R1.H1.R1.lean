import OMAReductions.R_arxiv_2205_09237_R1

-- Credit: @ihor-sokoliuk

/-! # Separate the common-intersection nerve from its flag completion -/

namespace OMA.R_arxiv_2205_09237_R1_H1_R1

open OMA.S_arxiv_2205_09237 (Clique cliqueGraph iterateClique IsHelly Realization)
open ContinuousMap (HomotopyEquiv)

/-- Finite Dowker equivalence in the barycentric coordinates of the problem. -/
def H1 : Prop :=
  ∀ (α β : Type) [Finite α] [Finite β] (R : α → β → Prop)
    (A : Set (α → ℝ)) (B : Set (β → ℝ)),
    (∀ x, x ∈ A ↔ (∀ i, 0 ≤ x i) ∧ HasSum x 1 ∧ ∃ j, ∀ i, 0 < x i → R i j) →
    (∀ y, y ∈ B ↔ (∀ j, 0 ≤ y j) ∧ HasSum y 1 ∧ ∃ i, ∀ j, 0 < y j → R i j) →
    Nonempty (HomotopyEquiv A B)

/-- The remaining comparison takes place on the same vertex set. The
nerve demands a common vertex, the flag complex only pairwise intersections. -/
def H2 : Prop :=
  ∀ (G : OMA.S_arxiv_2205_09237.Graph), Finite G.Vertex → ¬ IsHelly G →
    (∃ m : ℕ, 1 ≤ m ∧ IsHelly (iterateClique G m)) →
    let N : Set (Clique G → ℝ) :=
      {y : Clique G → ℝ | (∀ C, 0 ≤ y C) ∧ HasSum y 1 ∧
        ∃ v : G.Vertex, ∀ C : Clique G, 0 < y C → v ∈ C.val}
    Nonempty (HomotopyEquiv N (Realization (cliqueGraph G)))

lemma positive_support {α : Type} {x : α → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : HasSum x 1) :
    {i | 0 < x i}.Nonempty := by
  by_contra hn
  have hzero : x = 0 := funext fun i =>
    le_antisymm (le_of_not_gt fun h => hn ⟨i, h⟩) (hx i)
  rw [hzero] at hs
  exact one_ne_zero (hs.unique hasSum_zero)

/-- Extend a nonempty complete set to a nonempty maximal clique. -/
lemma extend_clique (G : OMA.S_arxiv_2205_09237.Graph) [Finite G.Vertex]
    {s : Set G.Vertex} (hne : s.Nonempty) (hc : G.graph.IsClique s) :
    ∃ C : Clique G, s ⊆ C.val := by
  let F := {t : Set G.Vertex | s ⊆ t ∧ G.graph.IsClique t}
  obtain ⟨t, ht, hmax⟩ := (Set.toFinite F).exists_maximal ⟨s, Set.Subset.rfl, hc⟩
  exact ⟨⟨t, hne.mono ht.1, ht.2, fun u htu hu =>
    Set.Subset.antisymm (hmax ⟨ht.1.trans htu, hu⟩ htu) htu⟩, ht.1⟩

/-- Apply the incidence relation between vertices and maximal cliques. -/
lemma to_nerve (dowker : H1) (G : OMA.S_arxiv_2205_09237.Graph) [Finite G.Vertex] :
    let N : Set (Clique G → ℝ) :=
      {y : Clique G → ℝ | (∀ C, 0 ≤ y C) ∧ HasSum y 1 ∧
        ∃ v : G.Vertex, ∀ C : Clique G, 0 < y C → v ∈ C.val}
    Nonempty (HomotopyEquiv (Realization G) N) := by
  intro N
  let A : Set (G.Vertex → ℝ) :=
    {x : G.Vertex → ℝ | (∀ v, 0 ≤ x v) ∧ HasSum x 1 ∧
      G.graph.IsClique {v | 0 < x v}}
  have : Finite (Clique G) := Finite.of_injective
    (fun C : Clique G => (C.val : Set G.Vertex)) (fun _ _ h => Subtype.ext h)
  apply dowker G.Vertex (Clique G) (fun i C => i ∈ C.val) A N _ (fun _ => Iff.rfl)
  intro x
  constructor
  · rintro ⟨hx, hs, hc⟩
    obtain ⟨C, hC⟩ := extend_clique G (positive_support hx hs) hc
    exact ⟨hx, hs, C, fun _ hi => hC hi⟩
  · rintro ⟨hx, hs, C, hC⟩
    exact ⟨hx, hs, SimpleGraph.IsClique.subset (fun {i} hi => hC i hi) C.property.2.1⟩

/-- In the already Helly case the two spaces agree as coordinate subsets. -/
lemma nerve_flag_of_helly (G : OMA.S_arxiv_2205_09237.Graph) (h : IsHelly G) :
    let N : Set (Clique G → ℝ) :=
      {y : Clique G → ℝ | (∀ C, 0 ≤ y C) ∧ HasSum y 1 ∧
        ∃ v : G.Vertex, ∀ C : Clique G, 0 < y C → v ∈ C.val}
    Nonempty (HomotopyEquiv N (Realization (cliqueGraph G))) := by
  intro N
  let F : Set (Clique G → ℝ) :=
    {y : Clique G → ℝ | (∀ C, 0 ≤ y C) ∧ HasSum y 1 ∧
      (cliqueGraph G).graph.IsClique {C | 0 < y C}}
  have he : N = F := by
    ext y
    constructor
    · rintro ⟨hy, hs, v, hv⟩
      exact ⟨hy, hs, fun {C} hC {D} hD hne => ⟨hne, v, hv C hC, hv D hD⟩⟩
    · rintro ⟨hy, hs, hc⟩
      refine ⟨hy, hs, h _ (positive_support hy hs) ?_⟩
      intro C hC D hD
      by_cases e : C = D
      · subst D
        obtain ⟨v, hv⟩ := C.property.1
        exact ⟨v, hv, hv⟩
      exact (hc hC hD e).2
  change Nonempty (HomotopyEquiv N F)
  rw [he]
  exact ⟨ContinuousMap.HomotopyEquiv.refl F⟩

lemma necessary (dowker : H1) (step : OMA.R_arxiv_2205_09237_R1.H1) : H2 := by
  intro G hG _ h
  obtain ⟨e⟩ := to_nerve dowker G
  obtain ⟨f⟩ := step G hG h
  exact ⟨e.symm.trans f⟩

theorem main : H1 → H2 → OMA.R_arxiv_2205_09237_R1.H1 := by
  intro dowker compare G hG h
  obtain ⟨e⟩ := to_nerve dowker G
  by_cases hh : IsHelly G
  · obtain ⟨f⟩ := nerve_flag_of_helly G hh
    exact ⟨e.trans f⟩
  · obtain ⟨f⟩ := compare G hG hh h
    exact ⟨e.trans f⟩

end OMA.R_arxiv_2205_09237_R1_H1_R1
