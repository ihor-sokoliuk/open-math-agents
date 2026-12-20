import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1
import Mathlib

/-!
# Active neighbors and induced forests for Conjecture 40

Credit: @ihor-sokoliuk

For an independent set A and disjoint S, a vertex in S can use neighbors in
S and shared neighbors in A. The union of subfamilies with two such choices
at each vertex captures every cycle. One member of this union may always be
kept when deleting the rest to form an induced forest.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R2

open SimpleGraph

/-- In the two-path case all maximum bipartitions are balanced. Each independent
half forces a common neighbor for every outside pair and two for every outside
nonedge, including pairs not contained in the opposite half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
    G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) →
    ¬ G.IsBipartite →
    (∀ S : Finset V,
      Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < G.pathCoverNumber + S.card) →
    (∀ B : Finset V,
      (G.induce (B : Set V)).IsBipartite →
      B.card = G.largestInducedBipartiteSubgraphSize →
      (G.induce (B : Set V)).pathCoverNumber < G.pathCoverNumber) →
    G.pathCoverNumber = 2 →
    (∀ A : Finset V, (∀ v ∈ A, ∀ w ∈ A, ¬ G.Adj v w) →
      2 * A.card ≤ G.largestInducedBipartiteSubgraphSize ∧
      (2 * A.card = G.largestInducedBipartiteSubgraphSize →
        ∀ u v : V, u ∉ A → v ∉ A → u ≠ v →
          ∃ x ∈ A, G.Adj u x ∧ G.Adj v x ∧
            (G.Adj u v ∨ ∃ y ∈ A, y ≠ x ∧ G.Adj u y ∧ G.Adj v y))) →
    G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤ 2 * G.largestInducedForestSize

/-- For at least three paths, each disjoint set S outside a large independent
set must contain a quantitatively large subfamily with two active neighbors
per vertex. The extra unit accounts for retaining one member of that subfamily. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
    G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) →
    ¬ G.IsBipartite →
    (∀ S : Finset V,
      Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < G.pathCoverNumber + S.card) →
    (∀ B : Finset V,
      (G.induce (B : Set V)).IsBipartite →
      B.card = G.largestInducedBipartiteSubgraphSize →
      (G.induce (B : Set V)).pathCoverNumber < G.pathCoverNumber) →
    3 ≤ G.pathCoverNumber →
    (∀ A S : Finset V, (∀ v ∈ A, ∀ w ∈ A, ¬ G.Adj v w) →
      G.largestInducedBipartiteSubgraphSize ≤ 2 * A.card → Disjoint A S →
      let R (T : Finset V) (v x : V) :=
        G.Adj v x ∧ (x ∈ T ∨ x ∈ A ∧ ∃ w ∈ T, w ≠ v ∧ G.Adj w x)
      ∃ T ⊆ S,
        2 * (A.card + (S \ T).card + (if T.Nonempty then 1 else 0)) ≤
          G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize ∧
        ∀ v ∈ T, ∃ x y, x ≠ y ∧ R T v x ∧ R T v y) →
    G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤ 2 * G.largestInducedForestSize

/-- Cycles force a nonempty set with two active neighbors per vertex.
A neighbor in A is active only if it is shared by another member. -/
def H3 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (A S : Finset V),
    Disjoint A S → (∀ v ∈ A, ∀ w ∈ A, ¬ G.Adj v w) →
    ¬ (G.induce (↑(A ∪ S) : Set V)).IsAcyclic →
    let R (T : Finset V) (v x : V) :=
      G.Adj v x ∧ (x ∈ T ∨ x ∈ A ∧ ∃ w ∈ T, w ≠ v ∧ G.Adj w x)
    ∃ T ⊆ S, 2 ≤ T.card ∧ ∀ v ∈ T, ∃ x y, x ≠ y ∧ R T v x ∧ R T v y

lemma forest_bound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A D : Finset V} (hd : Disjoint A D)
    (hf : (G.induce (↑(A ∪ D) : Set V)).IsAcyclic) :
    A.card + D.card ≤ G.largestInducedForestSize := by
  rw [← Finset.card_union_of_disjoint hd]
  unfold largestInducedForestSize
  apply le_csSup
  · refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨s, _, rfl⟩
    exact s.card_le_univ
  · exact ⟨_, hf, rfl⟩

/-- Delete all but one vertex of the maximal active core. This bound does
not use the path cover, connectivity, or maximal bipartition assumptions. -/
lemma core_bound (hc : H3) {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A S : Finset V} (ha : ∀ v ∈ A, ∀ w ∈ A, ¬ G.Adj v w) (hd : Disjoint A S) :
    let R (T : Finset V) (v x : V) :=
      G.Adj v x ∧ (x ∈ T ∨ x ∈ A ∧ ∃ w ∈ T, w ≠ v ∧ G.Adj w x)
    ∃ T ⊆ S, A.card + (S \ T).card + (if T.Nonempty then 1 else 0) ≤
      G.largestInducedForestSize ∧ ∀ v ∈ T, ∃ x y, x ≠ y ∧ R T v x ∧ R T v y := by
  classical
  let R (T : Finset V) (v x : V) :=
    G.Adj v x ∧ (x ∈ T ∨ x ∈ A ∧ ∃ w ∈ T, w ≠ v ∧ G.Adj w x)
  let good (T : Finset V) := ∀ v ∈ T, ∃ x y, x ≠ y ∧ R T v x ∧ R T v y
  let C := S.filter fun v => ∃ T ⊆ S, v ∈ T ∧ good T
  have all_in {T : Finset V} (ht : T ⊆ S) (hg : good T) : T ⊆ C := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨ht hv, T, ht, hv, hg⟩
  have mono {T : Finset V} (ht : T ⊆ C) {v x : V} (h : R T v x) : R C v x := by
    refine ⟨h.1, ?_⟩
    rcases h.2 with hx | ⟨hx, w, hw, hwv, e⟩
    · exact Or.inl (ht hx)
    exact Or.inr ⟨hx, w, ht hw, hwv, e⟩
  have bound {D : Finset V} (hs : D ⊆ S) (small : (D ∩ C).card ≤ 1) :
      A.card + D.card ≤ G.largestInducedForestSize := by
    apply forest_bound (hd.mono_right hs)
    by_contra bad
    obtain ⟨T, ht, htwo, hg⟩ := hc V G A D (hd.mono_right hs) ha bad
    have sub : T ⊆ D ∩ C :=
      Finset.subset_inter ht (all_in (ht.trans hs) hg)
    exact (by omega : ¬ 2 ≤ 1) (htwo.trans ((Finset.card_le_card sub).trans small))
  refine ⟨C, Finset.filter_subset _ _, ?_, ?_⟩
  · by_cases hn : C.Nonempty
    · rw [if_pos hn]
      obtain ⟨v, hv⟩ := hn
      have hv' := (Finset.mem_filter.mp hv).1
      have hs : insert v (S \ C) ⊆ S :=
        Finset.insert_subset hv' Finset.sdiff_subset
      have small : (insert v (S \ C) ∩ C).card ≤ 1 := by
        have sub : insert v (S \ C) ∩ C ⊆ ({v} : Finset V) := by
          intro x hx
          obtain ⟨hx, hxc⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact Finset.mem_singleton_self _
          exact False.elim ((Finset.mem_sdiff.mp hxs).2 hxc)
        simpa using Finset.card_le_card sub
      have h := bound hs small
      rw [Finset.card_insert_of_notMem (by simp [hv]), ← add_assoc] at h
      exact h
    · rw [if_neg hn, add_zero]
      apply bound Finset.sdiff_subset
      simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  intro v hv
  obtain ⟨_, T, ht, hvt, hg⟩ := Finset.mem_filter.mp hv
  obtain ⟨x, y, hxy, hx, hy⟩ := hg v hvt
  exact ⟨x, y, hxy, mono (all_in ht hg) hx, mono (all_in ht hg) hy⟩

/-- The one-vertex extension is available for every independent set. -/
lemma one_extension (hc : H3) {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hn : ¬ G.IsBipartite) {A : Finset V} (ha : ∀ v ∈ A, ∀ w ∈ A, ¬ G.Adj v w) :
    A.card + 1 ≤ G.largestInducedForestSize := by
  have outside : ∃ u, u ∉ A := by
    by_contra! h
    exact hn ⟨Coloring.mk (fun _ => (0 : Fin 2)) (fun {v w} e => (ha v (h v) w (h w) e).elim)⟩
  obtain ⟨u, hu⟩ := outside
  have hd := Finset.disjoint_singleton_right.mpr hu
  suffices h : (G.induce (↑(A ∪ {u}) : Set V)).IsAcyclic by
    simpa using forest_bound hd h
  by_contra bad
  obtain ⟨T, ht, big, _⟩ := hc V G A {u} hd ha bad
  have := Finset.card_le_card ht
  rw [Finset.card_singleton] at this
  omega

/-- If no larger forest is available, every pair off A has a common neighbor
in A. A nonedge requires two different common neighbors. -/
lemma outside_pair (hc : H3) {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} (ha : ∀ v ∈ A, ∀ w ∈ A, ¬ G.Adj v w)
    (bound : G.largestInducedForestSize ≤ A.card + 1) :
    ∀ u v : V, u ∉ A → v ∉ A → u ≠ v →
          ∃ x ∈ A, G.Adj u x ∧ G.Adj v x ∧
            (G.Adj u v ∨ ∃ y ∈ A, y ≠ x ∧ G.Adj u y ∧ G.Adj v y) := by
  intro u v hu hv huv
  have hd : Disjoint A {u, v} :=
    Finset.disjoint_insert_right.mpr ⟨hu, Finset.disjoint_singleton_right.mpr hv⟩
  have bad : ¬ (G.induce (↑(A ∪ {u, v}) : Set V)).IsAcyclic := by
    intro hf
    have h := forest_bound hd hf
    rw [Finset.card_pair huv] at h
    omega
  obtain ⟨T, ht, big, active⟩ := hc V G A {u, v} hd ha bad
  have he : T = {u, v} :=
    Finset.eq_of_subset_of_card_le ht (by simpa [Finset.card_pair huv] using big)
  subst T
  obtain ⟨x, y, hxy, hx, hy⟩ := active u (by simp)
  have classify (z : V) (hz : G.Adj u z ∧ (z ∈ ({u, v} : Finset V) ∨
      z ∈ A ∧ ∃ w ∈ ({u, v} : Finset V), w ≠ u ∧ G.Adj w z)) :
      z = v ∧ G.Adj u v ∨ z ∈ A ∧ G.Adj u z ∧ G.Adj v z := by
    rcases hz with ⟨e, h | ⟨h, w, hw, hwu, ew⟩⟩
    · have h' := Finset.mem_singleton.mp ((Finset.mem_insert.mp h).resolve_left e.ne.symm)
      exact Or.inl ⟨h', h' ▸ e⟩
    have h' := Finset.mem_singleton.mp ((Finset.mem_insert.mp hw).resolve_left hwu)
    exact Or.inr ⟨h, e, h' ▸ ew⟩
  rcases classify x hx with ⟨rfl, e⟩ | ⟨hxa, ex, fx⟩
  · rcases classify y hy with ⟨he, _⟩ | ⟨hya, ey, fy⟩
    · exact (hxy he.symm).elim
    exact ⟨y, hya, ey, fy, Or.inl e⟩
  refine ⟨x, hxa, ex, fx, ?_⟩
  rcases classify y hy with ⟨_, e⟩ | ⟨hya, ey, fy⟩
  · exact Or.inl e
  exact Or.inr ⟨y, hya, hxy.symm, ey, fy⟩

/-- Consequence for any two independent sides of total size b in a two-path
counterexample. Both sides have the same order and each same-side pair has
two distinct common neighbors on the opposite side. -/
lemma balanced_sides (hc : H3) {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hn : ¬ G.IsBipartite) (bound : 2 * G.largestInducedForestSize ≤
      2 + G.largestInducedBipartiteSubgraphSize)
    {A B : Finset V} (ha : ∀ v ∈ A, ∀ w ∈ A, ¬ G.Adj v w)
    (hb : ∀ v ∈ B, ∀ w ∈ B, ¬ G.Adj v w) (hd : Disjoint A B)
    (hsize : A.card + B.card = G.largestInducedBipartiteSubgraphSize) :
    A.card = B.card ∧ ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ G.Adj u x ∧ G.Adj v x ∧ G.Adj u y ∧ G.Adj v y := by
  have h1 := one_extension hc hn ha
  have h2 := one_extension hc hn hb
  refine ⟨by omega, ?_⟩
  intro u hu v hv huv
  have off {z} (hz : z ∈ B) : z ∉ A := fun h => Finset.disjoint_left.mp hd h hz
  obtain ⟨x, hx, ex, fx, h⟩ := outside_pair hc ha (by omega) u v (off hu) (off hv) huv
  obtain ⟨y, hy, hyx, ey, fy⟩ := h.resolve_left (hb u hu v hv)
  exact ⟨x, hx, y, hy, hyx.symm, ex, fx, ey, fy⟩

theorem main : H1 → H2 → H3 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1.H2 := by
  intro h1 h2 hc V _ _ G n conn cut hn scat strict
  have two : 2 ≤ G.pathCoverNumber := by
    obtain ⟨v⟩ := conn.nonempty
    let K := G.induce (↑(∅ : Finset V) : Set V)ᶜ
    have : Nonempty K.ConnectedComponent := ⟨K.connectedComponentMk ⟨v, by simp⟩⟩
    have pos : 0 < Nat.card K.ConnectedComponent := Nat.card_pos
    have h : Nat.card K.ConnectedComponent < G.pathCoverNumber + (∅ : Finset V).card :=
      scat ∅
    rw [Finset.card_empty] at h
    omega
  by_contra bad
  apply bad
  by_cases hp : G.pathCoverNumber = 2
  · apply h1 V G n conn cut hn scat strict hp
    intro A ha
    have := one_extension hc hn ha
    refine ⟨by omega, ?_⟩
    intro h
    exact outside_pair hc ha (by omega)
  apply h2 V G n conn cut hn scat strict (by omega)
  intro A S ha _ hd
  obtain ⟨T, ht, bound, hg⟩ := core_bound hc ha hd
  exact ⟨T, ht, by omega, hg⟩

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R2

