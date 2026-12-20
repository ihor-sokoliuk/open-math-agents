import OMAReductions.R_wp_journal_of_combinatorial_theory_R2

/-!
# Countable cofinality for connected graphs under induced embeddings

Connected countable members suffice as tests for cofinality. A universal
host supplies a cofinal family by taking its connected components.
Conversely the component embeddings can be made independent by assigning
distinct natural-number labels to the components of the input.

The index type may be empty. The open input concerns recursive
enumerability of cofinality and does not require a computable presentation
of the witnessing graphs.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_wp_journal_of_combinatorial_theory_R2_H1_R1

open SimpleGraph OMA.S_wp_journal_of_combinatorial_theory

/-- Countable cofinality, testing and using only connected graphs. -/
def H1 : Prop :=
  REPred (fun C : List GraphCode =>
    (∀ c ∈ C, (decodeGraph c).Connected) ∧
    (∃ (I : Type) (V : I → Type) (G : ∀ i, SimpleGraph (V i)),
      Countable I ∧ (∀ i, Countable (V i) ∧ (G i).Connected ∧ isFree C (G i)) ∧
      ∀ (W : Type) (H : SimpleGraph W), Countable W → H.Connected → isFree C H →
        ∃ i : I, Nonempty (H ↪g G i)))

/-- Countably many copies of every member with no edges across different
labels. The members themselves need not be connected. -/
def H2 : Prop :=
  ∀ C : List GraphCode, (∀ c ∈ C, (decodeGraph c).Connected) →
    ∀ (I : Type) (V : I → Type) (G : ∀ i, SimpleGraph (V i)),
    Countable I → (∀ i, Countable (V i) ∧ isFree C (G i)) →
    ∃ (X : Type) (U : SimpleGraph X) (tag : X → ℕ), Countable X ∧ isFree C U ∧
      (∀ x y, U.Adj x y → tag x = tag y) ∧
      ∀ (i : I) (n : ℕ), ∃ f : G i ↪g U, ∀ v, tag (f v) = n

/-- Restriction to a connected component preserves ordinary subgraph avoidance. -/
theorem component_free {W : Type} {H : SimpleGraph W} {C : List GraphCode}
    (h : isFree C H) (s : H.ConnectedComponent) : isFree C s.toSimpleGraph := by
  rintro c hc ⟨f, hf⟩
  apply h c hc
  refine ⟨s.toSimpleGraph_hom.comp f, ?_⟩
  intro x y hxy
  exact hf (Subtype.ext hxy)

/-- Every connected graph embedded in the host embeds in one component. -/
theorem component_embedding {W X : Type} {H : SimpleGraph W} {U : SimpleGraph X}
    (hc : H.Connected) (f : H ↪g U) :
    ∃ s : U.ConnectedComponent, Nonempty (H ↪g s.toSimpleGraph) := by
  obtain ⟨w⟩ := hc.nonempty
  let s := U.connectedComponentMk (f w)
  have hm (v : W) : f v ∈ s := ConnectedComponent.sound ((hc v w).map f.toHom)
  let g : H ↪g s.toSimpleGraph := {
    toFun := fun v => ⟨f v, hm v⟩
    inj' := fun _ _ h => f.injective (congrArg Subtype.val h)
    map_rel_iff' := by
      intro u v
      exact f.map_rel_iff }
  exact ⟨s, ⟨g⟩⟩

/-- Distinct component labels guarantee injectivity and reflection of adjacency. -/
theorem assemble {W X : Type} (H : SimpleGraph W) (U : SimpleGraph X)
    (tag : X → ℕ) (htag : ∀ x y, U.Adj x y → tag x = tag y)
    (key : H.ConnectedComponent → ℕ) (hk : Function.Injective key)
    (F : ∀ s : H.ConnectedComponent, s.toSimpleGraph ↪g U)
    (hF : ∀ (s : H.ConnectedComponent) (w : s), tag (F s w) = key s) :
    Nonempty (H ↪g U) := by
  let f (v : W) := F (H.connectedComponentMk v) ⟨v, rfl⟩
  have hf (v : W) : tag (f v) = key (H.connectedComponentMk v) := hF _ _
  have hr (v : W) (s : H.ConnectedComponent) (hv : H.connectedComponentMk v = s) :
      f v = F s ⟨v, hv⟩ := by
    subst s
    rfl
  have hi : Function.Injective f := by
    intro u v h
    have he : H.connectedComponentMk v = H.connectedComponentMk u :=
      hk (by rw [← hf, ← hf, h])
    rw [hr v _ he] at h
    exact congrArg Subtype.val ((F (H.connectedComponentMk u)).injective h)
  have hadj (u v : W) : U.Adj (f u) (f v) ↔ H.Adj u v := by
    by_cases he : H.connectedComponentMk v = H.connectedComponentMk u
    · rw [hr v _ he, hr u (H.connectedComponentMk u) rfl]
      exact (F _).map_rel_iff
    · constructor
      · intro h
        exact (he (hk (by rw [← hf, ← hf]; exact (htag _ _ h).symm))).elim
      · intro h
        exact (he (ConnectedComponent.connectedComponentMk_eq_of_adj h.symm)).elim
  exact ⟨{ toFun := f, inj' := hi, map_rel_iff' := hadj _ _ }⟩

/-- For connected forbidden graphs the new criterion is exact. -/
theorem cofinal_iff (h2 : H2) (C : List GraphCode)
    (hC : ∀ c ∈ C, (decodeGraph c).Connected) :
    hasStrongUniversal C ↔
    (∃ (I : Type) (V : I → Type) (G : ∀ i, SimpleGraph (V i)),
      Countable I ∧ (∀ i, Countable (V i) ∧ (G i).Connected ∧ isFree C (G i)) ∧
      ∀ (W : Type) (H : SimpleGraph W), Countable W → H.Connected → isFree C H →
        ∃ i : I, Nonempty (H ↪g G i)) := by
  constructor
  · rintro ⟨X, U, hX, hU, hu⟩
    refine ⟨U.ConnectedComponent, fun s => s.supp, fun s => s.toSimpleGraph,
      ?_, ?_, ?_⟩
    · unfold SimpleGraph.ConnectedComponent
      infer_instance
    · intro s
      exact ⟨inferInstance, s.connected_toSimpleGraph, component_free hU s⟩
    · intro W H hw hc hf
      obtain ⟨f⟩ := hu W H hw hf
      exact component_embedding hc f
  · rintro ⟨I, V, G, hI, hG, hcof⟩
    obtain ⟨X, U, tag, hX, hU, ht, hcopies⟩ :=
      h2 C hC I V G hI (fun i => ⟨(hG i).1, (hG i).2.2⟩)
    refine ⟨X, U, hX, hU, ?_⟩
    intro W H hw hf
    have : Countable H.ConnectedComponent := by
      unfold SimpleGraph.ConnectedComponent
      infer_instance
    obtain ⟨key, hk⟩ := exists_injective_nat H.ConnectedComponent
    have hpiece (s : H.ConnectedComponent) :
        ∃ f : s.toSimpleGraph ↪g U, ∀ v, tag (f v) = key s := by
      obtain ⟨i, ⟨g⟩⟩ := hcof s.supp s.toSimpleGraph inferInstance
        s.connected_toSimpleGraph (component_free hf s)
      obtain ⟨f, htag⟩ := hcopies i (key s)
      exact ⟨g.trans f, fun v => htag (g v)⟩
    choose F hF using hpiece
    exact assemble H U tag ht key hk F hF

theorem main : H1 → H2 → OMA.R_wp_journal_of_combinatorial_theory_R2.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold OMA.R_wp_journal_of_combinatorial_theory_R2.H1
  convert h1 using 1
  funext C
  apply propext
  constructor
  · rintro ⟨hc, hu⟩
    exact ⟨hc, (cofinal_iff h2 C hc).mp hu⟩
  · rintro ⟨hc, hf⟩
    exact ⟨hc, (cofinal_iff h2 C hc).mpr hf⟩

end OMA.R_wp_journal_of_combinatorial_theory_R2_H1_R1


