import OMAReductions.R_arxiv_2303_15610_R1

/-!
# Crossing obstructions to closing Hamiltonian paths

In the crossing graph the vertices are the original undirected edges.
If no crossing-free cycle exists, every crossing-free order is blocked
by its closing edge. When that edge has just one crossing neighbor,
the neighbor is forced in every such path between its endpoints.
Counting these exceptions strengthens the degree-sum lower bound.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_arxiv_2303_15610_R1_H2_R1

open OMA.S_arxiv_2303_15610 Finset
open scoped Classical

/-- Open prescribed-endpoint path assertion. -/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (D : Drawing n),
    ¬ (∀ (e : Edge n) (u v : Fin n),
      e.val = s(u, v) → Set.range (D.edge e) = segment ℝ (D.vertex u) (D.vertex v)) →
    ∀ a b : Fin n, a ≠ b →
      ∃ p : Equiv.Perm (Fin n), p ⟨0, by omega⟩ = a ∧ p ⟨n - 1, by omega⟩ = b ∧
        CrossingFree D (PathEdges p)

/-- Remaining cycle case. Every edge is crossed, and the number of
unordered crossing pairs meets the bound corrected by forced edges. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (D : Drawing n),
    ¬ (∀ (e : Edge n) (u v : Fin n),
      e.val = s(u, v) → Set.range (D.edge e) = segment ℝ (D.vertex u) (D.vertex v)) →
    let G := SimpleGraph.fromRel (fun e f : Edge n =>
      ∃ t u : unitInterval, (t : ℝ) ∈ Set.Ioo 0 1 ∧ (u : ℝ) ∈ Set.Ioo 0 1 ∧
        D.edge e t = D.edge f u)
    let F := univ.filter fun e : Edge n => ∃ f : Edge n, G.Adj e f ∧
      ∀ p : Equiv.Perm (Fin n), e.val = s(p ⟨0, by omega⟩, p ⟨n - 1, by omega⟩) →
        CrossingFree D (PathEdges p) → f ∈ PathEdges p
    (∀ e, ∃ f, G.Adj e f) →
    2 * n.choose 2 ≤ 2 * G.edgeFinset.card + F.card →
    ∃ p : Equiv.Perm (Fin n), CrossingFree D (CycleEdges p)

/-- Failure to close an order gives a crossing with a path edge
sharing neither endpoint of the closing edge. -/
def H3 : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (D : Drawing n) (p : Equiv.Perm (Fin n)) (e : Edge n),
    e.val = s(p ⟨0, by omega⟩, p ⟨n - 1, by omega⟩) →
    CrossingFree D (PathEdges p) → ¬ CrossingFree D (CycleEdges p) →
    ∃ f ∈ PathEdges p, e ≠ f ∧ (∀ v ∈ e.val, v ∉ f.val) ∧
      ∃ t u : unitInterval, (t : ℝ) ∈ Set.Ioo 0 1 ∧ (u : ℝ) ∈ Set.Ioo 0 1 ∧
        D.edge e t = D.edge f u

theorem edge_count (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  calc
    _ = Fintype.card (Sym2.diagSetᶜ : Set (Sym2 (Fin n))) := Fintype.card_congr (Equiv.refl _)
    _ = _ := by rw [Sym2.card_diagSet_compl, Fintype.card_fin]

theorem degree_count {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset V) (h : ∀ v, ∃ w, G.Adj v w)
    (hforced : ∀ v, G.degree v ≤ 1 → v ∈ F) :
    Fintype.card V ≤ 2 * G.edgeFinset.card ∧
    2 * Fintype.card V ≤ 2 * G.edgeFinset.card + F.card := by
  have h1 (v : V) : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).mpr (h v)
  have h2 (v : V) : 2 ≤ G.degree v + (if v ∈ F then 1 else 0) := by
    split
    · have := h1 v
      omega
    · rename_i hv
      have := mt (hforced v) hv
      omega
  rw [← G.sum_degrees_eq_twice_card_edges]
  constructor
  · simpa using sum_le_sum (s := univ) (fun v _ => show 1 ≤ G.degree v from h1 v)
  · have hsum := sum_le_sum (s := univ) (fun v _ => h2 v)
    simpa [sum_add_distrib, mul_comm] using hsum

theorem obstruction (paths : H1) (close : H3) (n : ℕ) (hn : 4 ≤ n) (D : Drawing n) :
    ¬ (∀ (e : Edge n) (u v : Fin n),
      e.val = s(u, v) → Set.range (D.edge e) = segment ℝ (D.vertex u) (D.vertex v)) →
    (¬ ∃ p : Equiv.Perm (Fin n), CrossingFree D (CycleEdges p)) →
    let G := SimpleGraph.fromRel (fun e f : Edge n =>
      ∃ t u : unitInterval, (t : ℝ) ∈ Set.Ioo 0 1 ∧ (u : ℝ) ∈ Set.Ioo 0 1 ∧
        D.edge e t = D.edge f u)
    let F := univ.filter fun e : Edge n => ∃ f : Edge n, G.Adj e f ∧
      ∀ p : Equiv.Perm (Fin n), e.val = s(p ⟨0, by omega⟩, p ⟨n - 1, by omega⟩) →
        CrossingFree D (PathEdges p) → f ∈ PathEdges p
    (∀ e, ∃ f, G.Adj e f) ∧ n.choose 2 ≤ 2 * G.edgeFinset.card ∧
      2 * n.choose 2 ≤ 2 * G.edgeFinset.card + F.card := by
  intro hnon hbad G F
  have hit (e : Edge n) (p : Equiv.Perm (Fin n))
      (he : e.val = s(p ⟨0, by omega⟩, p ⟨n - 1, by omega⟩))
      (hp : CrossingFree D (PathEdges p)) :
      ∃ f ∈ PathEdges p, G.Adj e f := by
    obtain ⟨f, hf, hef, _, hcross⟩ := close n hn D p e he hp (fun h => hbad ⟨p, h⟩)
    exact ⟨f, hf, (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hef, Or.inl hcross⟩⟩
  have cover (e : Edge n) : ∃ f, G.Adj e f := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa only [Sym2.mk_isDiag_iff] using he
      obtain ⟨p, ha, hb, hp⟩ := paths n hn D hnon a b hab
      obtain ⟨f, _, hf⟩ := hit ⟨s(a, b), he⟩ p (by rw [ha, hb]) hp
      exact ⟨f, hf⟩
  have forced (e : Edge n) (he : G.degree e ≤ 1) : e ∈ F := by
    obtain ⟨f, hf⟩ := cover e
    refine mem_filter.mpr ⟨mem_univ _, f, hf, ?_⟩
    intro p hep hp
    obtain ⟨g, hg, hge⟩ := hit e p hep hp
    have hcard : (G.neighborFinset e).card ≤ 1 := he
    have heq : g = f := card_le_one_iff.mp hcard
      ((G.mem_neighborFinset e g).mpr hge) ((G.mem_neighborFinset e f).mpr hf)
    exact heq ▸ hg
  have hh := degree_count G F cover forced
  rw [edge_count] at hh
  exact ⟨cover, hh⟩

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2303_15610_R1.H2 := by
  intro paths dense close
  refine ⟨?_, paths⟩
  intro n hn D hnon
  by_contra hbad
  obtain ⟨cover, _, count⟩ := obstruction paths close n hn D hnon hbad
  exact hbad (dense n hn D hnon cover count)

theorem converse (h : OMA.R_arxiv_2303_15610_R1.H2) : H1 ∧ H2 :=
  ⟨h.2, fun n hn D hnon _ _ => h.1 n hn D hnon⟩

end OMA.R_arxiv_2303_15610_R1_H2_R1

