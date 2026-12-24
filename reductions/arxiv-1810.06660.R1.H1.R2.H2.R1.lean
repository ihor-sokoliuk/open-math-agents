import OMAReductions.R_arxiv_1810_06660_R1_H1_R2

-- Credit: @ihor-sokoliuk

/-!
Reserve all colors forced by the exclusive neighbors, then check only
whole components of common neighbors linked by overlapping residual lists.
Two colors per list suffice for this reduction. The coloring hypotheses
and the neighborhood calculation follow reductions/arxiv-1810.06660.R1.H1.R2.lean.
-/

namespace OMA.R_arxiv_1810_06660_R1_H1_R2_H2_R1

open SimpleGraph

/-- For lists of size at most two, Hall's inequalities need only be checked
on whole overlap components. The two cut conditions express closure and
connectedness, respectively, and allow isolated empty lists. -/
def H1 : Prop :=
  ∀ (α β : Type) [DecidableEq α] [DecidableEq β] (U : Finset α) (L : α → Finset β),
    (∀ x ∈ U, (L x).card ≤ 2) →
    (∀ S ⊆ U, S.Nonempty → Disjoint (S.biUnion L) ((U \ S).biUnion L) →
      (∀ T ⊆ S, T.Nonempty → T ≠ S → ¬ Disjoint (T.biUnion L) ((S \ T).biUnion L)) →
      S.card ≤ (S.biUnion L).card) →
    ∀ S ⊆ U, S.card ≤ (S.biUnion L).card

/-- A partial coloring with distinct forced colors and enough residual
colors in each whole overlap component of common neighbors. -/
def H2 : Prop := ∀ (n k ℓ μ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsSRGWith n k ℓ μ → 4 ≤ k → k + 3 ≤ n → 1 ≤ μ → μ < k →
    n ≤ 2 * k → 7 * k < 6 * n → G.Connected → Even n →
    ∃ (u w : Fin n) (c : Fin n → Fin n → Fin k), u ≠ w ∧ ¬ G.Adj u w ∧
      (∀ x y, c x y = c y x) ∧
      (∀ x y z, x ≠ u → x ≠ w → y ≠ u → y ≠ w → z ≠ u → z ≠ w →
        G.Adj x y → G.Adj x z → c x y = c x z → y = z) ∧
      let L := fun x : {x // G.Adj u x} =>
        (Finset.univ : Finset (Fin k)) \ (((G.neighborFinset x.val).erase u).erase w).image (c x.val)
      let E := (Finset.univ : Finset {x // G.Adj u x}).filter fun x => ¬ G.Adj w x.val
      let U := Finset.univ \ E
      let R := fun x => L x \ E.biUnion L
      E.card = (E.biUnion L).card ∧
      ∀ S ⊆ U, S.Nonempty → Disjoint (S.biUnion R) ((U \ S).biUnion R) →
        (∀ T ⊆ S, T.Nonempty → T ≠ S → ¬ Disjoint (T.biUnion R) ((S \ T).biUnion R)) →
        S.card ≤ (S.biUnion R).card

/-- Distinct whole components are disjoint. In particular the number
of component inequalities is at most the number of indices. -/
theorem component_count {α β : Type} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (L : α → Finset β) (C : Finset (Finset α))
    (hc : ∀ S ∈ C, S ⊆ U ∧ S.Nonempty ∧ Disjoint (S.biUnion L) ((U \ S).biUnion L) ∧
      ∀ T ⊆ S, T.Nonempty → T ≠ S → ¬ Disjoint (T.biUnion L) ((S \ T).biUnion L)) :
    C.card ≤ U.card := by
  have sub {S T : Finset α} (hs : S ∈ C) (ht : T ∈ C) {x : α} (hx : x ∈ S) (hy : x ∈ T) :
      S ⊆ T := by
    have h : S ∩ T = S := by
      by_contra hne
      apply (hc S hs).2.2.2 (S ∩ T) Finset.inter_subset_left
        ⟨x, Finset.mem_inter.mpr ⟨hx,hy⟩⟩ hne
      have hsub : S \ (S ∩ T) ⊆ U \ T := by
        intro y h
        obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp h
        exact Finset.mem_sdiff.mpr ⟨(hc S hs).1 h1,fun h3 => h2 (Finset.mem_inter.mpr ⟨h1,h3⟩)⟩
      exact Disjoint.mono
        (Finset.biUnion_subset_biUnion_of_subset_left L Finset.inter_subset_right)
        (Finset.biUnion_subset_biUnion_of_subset_left L hsub) (hc T ht).2.2.1
    exact h ▸ (Finset.inter_subset_right : S ∩ T ⊆ T)
  have hd : (C : Set (Finset α)).PairwiseDisjoint id := by
    intro S hs T ht hne
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      hne (Finset.Subset.antisymm (sub hs ht hx hy) (sub ht hs hy hx))
  calc
    C.card = ∑ _S ∈ C, 1 := by simp
    _ ≤ ∑ S ∈ C, S.card := Finset.sum_le_sum fun S hs => Finset.card_pos.mpr (hc S hs).2.1
    _ = (C.biUnion id).card := (Finset.card_biUnion hd).symm
    _ ≤ U.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun S hs => (hc S hs).1)

/-- The universe of residual indices has exactly μ elements in this graph. -/
theorem residual_count {n k ℓ μ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hg : G.IsSRGWith n k ℓ μ) {u w : Fin n} (hu : u ≠ w) (hn : ¬ G.Adj u w) :
    let E := (Finset.univ : Finset {x // G.Adj u x}).filter fun x => ¬ G.Adj w x.val
    (Finset.univ \ E).card = μ := by
  intro E
  let U := Finset.univ \ E
  have h (x : {x // G.Adj u x}) : x ∈ U ↔ G.Adj w x.val := by simp [U,E]
  let e : U ≃ G.commonNeighbors u w :=
    { toFun := fun x => ⟨x.val.val,x.val.property,(h x.val).mp x.property⟩
      invFun := fun x => ⟨⟨x.val,x.property.1⟩,(h _).mpr x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_coe U).symm.trans ((Fintype.card_congr e).trans (hg.of_not_adj hu hn))

/-- The exact contribution from indices outside the reserved set. -/
theorem reserve_identity {α β : Type} [DecidableEq α] [DecidableEq β]
    (L : α → Finset β) {E S : Finset α} (h : E ⊆ S) :
    (S.biUnion L).card = ((S \ E).biUnion (fun x => L x \ E.biUnion L)).card +
      (E.biUnion L).card := by
  have he : (S \ E).biUnion (fun x => L x \ E.biUnion L) = S.biUnion L \ E.biUnion L := by
    ext i
    constructor
    · intro hi
      obtain ⟨x,hx,hix⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hix
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
        ⟨x,(Finset.mem_sdiff.mp hx).1,h1⟩, h2⟩
    · intro hi
      obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨x,hx,hix⟩ := Finset.mem_biUnion.mp hs
      have hne : x ∉ E := fun hx' => hn (Finset.mem_biUnion.mpr ⟨x,hx',hix⟩)
      exact Finset.mem_biUnion.mpr
        ⟨x,Finset.mem_sdiff.mpr ⟨hx,hne⟩,Finset.mem_sdiff.mpr ⟨hix,hn⟩⟩
  rw [he, Finset.card_sdiff_add_card_eq_card (Finset.biUnion_subset_biUnion_of_subset_left L h)]

/-- A neighbor of u has exactly two available colors if also adjacent to w,
and exactly one otherwise. Both deleted vertices are removed from the image. -/
theorem list_size {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hg : G.IsRegularOfDegree k) (hk : 4 ≤ k) {u w : Fin n} (hu : u ≠ w)
    (hn : ¬ G.Adj u w) (c : Fin n → Fin n → Fin k)
    (hp : ∀ x y z, x ≠ u → x ≠ w → y ≠ u → y ≠ w → z ≠ u → z ≠ w →
      G.Adj x y → G.Adj x z → c x y = c x z → y = z) (x : {x // G.Adj u x}) :
    ((Finset.univ : Finset (Fin k)) \
      (((G.neighborFinset x.val).erase u).erase w).image (c x.val)).card =
      if G.Adj w x.val then 2 else 1 := by
  have hxu : G.Adj x.val u := x.property.symm
  have hne : x.val ≠ w := fun e => hn (e ▸ x.property)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injOn]
  · rw [Finset.card_erase_eq_ite, Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hxu),
      card_neighborFinset_eq_degree, hg x.val]
    have he : w ∈ (G.neighborFinset x.val).erase u ↔ G.Adj w x.val := by
      rw [Finset.mem_erase, G.mem_neighborFinset, and_iff_right hu.symm, G.adj_comm]
    rw [if_congr he rfl rfl]
    split <;> omega
  · intro y hy z hz e
    obtain ⟨hyw,hy'⟩ := Finset.mem_erase.mp hy
    obtain ⟨hzw,hz'⟩ := Finset.mem_erase.mp hz
    obtain ⟨hyu,hyx⟩ := Finset.mem_erase.mp hy'
    obtain ⟨hzu,hzx⟩ := Finset.mem_erase.mp hz'
    exact hp x.val y z hxu.ne hne hyu hyw hzu hzw
      ((G.mem_neighborFinset _ _).mp hyx) ((G.mem_neighborFinset _ _).mp hzx) e

theorem main : H1 → H2 → OMA.R_arxiv_1810_06660_R1_H1_R2.H2 := by
  intro components partialColor n k ℓ μ G inst hg hk hkn hμ hμk hd hu hc he
  obtain ⟨u,w,c,huw,hn,hs,hp,hE,ht⟩ := partialColor n k ℓ μ G hg hk hkn hμ hμk hd hu hc he
  refine ⟨u,w,c,huw,hn,hs,hp,?_⟩
  intro L S hS
  let A := {x // G.Adj u x}
  let E := (Finset.univ : Finset A).filter fun x => ¬ G.Adj w x.val
  let U := Finset.univ \ E
  let R := fun x => L x \ E.biUnion L
  have hsub : E ⊆ S := fun x hx => hS x (Finset.mem_filter.mp hx).2
  have small : ∀ x ∈ U, (R x).card ≤ 2 := by
    intro x _
    apply (Finset.card_le_card (Finset.sdiff_subset : R x ⊆ L x)).trans
    change ((Finset.univ : Finset (Fin k)) \
      (((G.neighborFinset x.val).erase u).erase w).image (c x.val)).card ≤ 2
    rw [list_size G hg.regular hk huw hn c hp x]
    split <;> decide
  have hrest : S \ E ⊆ U := fun _ hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
  have hr := components A (Fin k) U R small ht (S \ E) hrest
  rw [reserve_identity L hsub, ← hE]
  exact (Finset.card_sdiff_add_card_eq_card hsub).symm.le.trans (Nat.add_le_add_right hr _)

end OMA.R_arxiv_1810_06660_R1_H1_R2_H2_R1
