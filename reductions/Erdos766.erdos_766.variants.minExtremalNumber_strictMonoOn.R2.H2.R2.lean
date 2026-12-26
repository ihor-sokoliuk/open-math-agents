import OMAReductions.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2
import Mathlib

/-!
Credit: @ihor-sokoliuk
The dense interior range and the one-edge deletion argument come from
the parent reduction, https://github.com/lefttosolve2/open-math-agents/pull/116052.
The new obstruction counts injections by their unique defect and retains
local exchanges after removing one host edge. Containment is non-induced.
-/

open Filter SimpleGraph
open scoped SimpleGraph

namespace OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2_H2_R2

def H1 : Prop := ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, k < l → l+1 < k^2/4 → 2*k-3 < l+1 →
  ¬ ∃ (B : SimpleGraph (Fin k)) (t : ℕ), B.edgeSet.ncard = l+1 ∧ B.IsBipartite ∧
    t < n^2/4 ∧
    (∀ A : SimpleGraph (Fin k), A.edgeSet.ncard = l → A.IsBipartite →
      ∃ X : SimpleGraph (Fin n), A.Free X ∧ X.edgeSet.ncard = t) ∧
    ∀ e : B.edgeSet, let A := B.deleteEdges {e.val}
    ∀ G : SimpleGraph (Fin n), A.Free G → t ≤ G.edgeSet.ncard →
    G.edgeSet.ncard = t ∧
    let M := (⊤ : SimpleGraph (Fin n)).edgeSet \ G.edgeSet
    let P := fun f : Fin k ↪ Fin n =>
      ∃ d : B.edgeSet, A.Free (B.deleteEdges {d.val}) ∧
        (B.deleteEdges {d.val}).map f ≤ G ∧ f.sym2Map d.val ∉ G.edgeSet
    (∀ x ∈ M, ∃ f : Fin k ↪ Fin n, P f ∧ (B.map f).edgeSet \ G.edgeSet = {x}) ∧
    (n.choose 2 - G.edgeSet.ncard) * Nat.card (B ≃g B) ≤ {f | P f}.ncard ∧
    ∀ L T : Set (Sym2 (Fin n)), L ⊆ G.edgeSet → T ⊆ M → L.ncard < T.ncard → T.ncard ≤ 2 →
      ∃ f : Fin k ↪ Fin n, (B.map f).edgeSet ⊆ (G.edgeSet \ L) ∪ T

def H2 : Prop := ∀ (k n : ℕ) (A B : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)),
    A.Free G → B.Free G → extremalNumber n B = G.edgeSet.ncard →
    let M := (⊤ : SimpleGraph (Fin n)).edgeSet \ G.edgeSet
    let P := fun f : Fin k ↪ Fin n =>
      ∃ d : B.edgeSet, A.Free (B.deleteEdges {d.val}) ∧
        (B.deleteEdges {d.val}).map f ≤ G ∧ f.sym2Map d.val ∉ G.edgeSet
    (∀ x ∈ M, ∃ f : Fin k ↪ Fin n, P f ∧ (B.map f).edgeSet \ G.edgeSet = {x}) ∧
    (n.choose 2 - G.edgeSet.ncard) * Nat.card (B ≃g B) ≤ {f | P f}.ncard ∧
    ∀ L T : Set (Sym2 (Fin n)), L ⊆ G.edgeSet → T ⊆ M → L.ncard < T.ncard →
      ∃ f : Fin k ↪ Fin n, (B.map f).edgeSet ⊆ (G.edgeSet \ L) ∪ T

lemma minimum_bipartite {n k l : ℕ} (hl : l ≤ k^2/4) :
    ∃ B : SimpleGraph (Fin k), B.edgeSet.ncard = l ∧ B.IsBipartite ∧
      ∀ C : SimpleGraph (Fin k), C.edgeSet.ncard = l → C.IsBipartite →
        extremalNumber n B ≤ extremalNumber n C := by
  classical
  let P := fun t => ∃ B : SimpleGraph (Fin k), B.edgeSet.ncard = l ∧ B.IsBipartite ∧
    extremalNumber n B = t
  have hex : ∃ t, P t := by
    obtain ⟨G, hg, hb⟩ := Erdos766Minimum.exists_bipartite_of_edge_count_le hl
    exact ⟨_, G, hg, hb, rfl⟩
  obtain ⟨B,he,hb,ht⟩ := Nat.find_spec hex
  refine ⟨B, he, hb, ?_⟩
  intro C hc hcb
  rw [ht]
  exact Nat.find_min' hex (show P (extremalNumber n C) from ⟨C,hc,hcb,rfl⟩)

/-- An extremal witness can be trimmed to any prescribed smaller edge count. -/
lemma trim_host {k n t : ℕ} {A : SimpleGraph (Fin k)}
    (ha : 0 < A.edgeSet.ncard) (ht : t ≤ extremalNumber n A) :
    ∃ G : SimpleGraph (Fin n), A.Free G ∧ G.edgeSet.ncard = t := by
  classical
  have hne : A ≠ ⊥ := by intro h; simp [h] at ha
  obtain ⟨X, hd, hmax⟩ := exists_isExtremal_free (V := Fin n) hne
  let _ : DecidableRel X.Adj := hd
  have hx : X.edgeSet.ncard = extremalNumber n A := by
    simpa [← Set.ncard_coe_finset] using (isExtremal_free_iff.mp hmax).2
  obtain ⟨S, hs, ht'⟩ := Set.exists_subset_card_eq (ht.trans hx.ge)
  have he : (fromEdgeSet S).edgeSet = S := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left]
    exact Set.disjoint_left.mpr fun _ he => X.not_isDiag_of_mem_edgeSet (hs he)
  have hle : fromEdgeSet S ≤ X := edgeSet_subset_edgeSet.mp (he.symm ▸ hs)
  exact ⟨fromEdgeSet S, fun hc => hmax.prop (hc.mono_right hle), he.symm ▸ ht'⟩

lemma deletion_equality {k n l : ℕ} {B : SimpleGraph (Fin k)}
    (he : B.edgeSet.ncard = l+1) (hb : B.IsBipartite)
    (hlow : ∀ A : SimpleGraph (Fin k), A.edgeSet.ncard = l → A.IsBipartite →
      extremalNumber n B ≤ extremalNumber n A)
    (e : B.edgeSet) :
    extremalNumber n (B.deleteEdges {e.val}) = extremalNumber n B := by
  have hle := B.deleteEdges_le {e.val}
  refine le_antisymm (IsContained.of_le hle).extremalNumber_le
    (hlow _ ?_ (Colorable.mono_left hle hb))
  rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem e.property, he]
  omega

theorem main : H1 → H2 → OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2.H2 := by
  classical
  intro h1 h2 k
  by_cases hk : 0 < k
  · filter_upwards [h1 k, Erdos766Minimum.eventually_bipartite_extremal_lt_quarter k hk]
      with n hobs hsmall l hkl hl hden
    obtain ⟨B, he, hb, hmin⟩ := minimum_bipartite (n := n) hl.le
    by_contra hfail
    have hlow : ∀ A : SimpleGraph (Fin k), A.edgeSet.ncard = l → A.IsBipartite →
        extremalNumber n B ≤ extremalNumber n A := by
      intro A ha hab
      apply le_of_not_gt
      intro hlt
      exact hfail ⟨A, ha, hab, fun C hc hcb => hlt.trans_le (hmin C hc hcb)⟩
    refine hobs l hkl hl hden ⟨B, extremalNumber n B, he, hb, hsmall B hb, ?_, ?_⟩
    · intro A ha hab
      exact trim_host (by omega) (hlow A ha hab)
    · intro e A G hag ht
      have hbg : B.Free G := fun hc => hag ((IsContained.of_le (B.deleteEdges_le {e.val})).trans hc)
      have hupper : G.edgeSet.ncard ≤ extremalNumber n A := by
        simpa [← Set.ncard_coe_finset] using card_edgeFinset_le_extremalNumber hag
      have heq := deletion_equality he hb hlow e
      have ht' : G.edgeSet.ncard = extremalNumber n B :=
        le_antisymm (hupper.trans heq.le) ht
      obtain ⟨hu, hcount, hx⟩ := h2 k n A B G hag hbg ht'.symm
      exact ⟨ht', hu, hcount, fun L T hL hT hlt _ => hx L T hL hT hlt⟩
  · filter_upwards with n l _ hl
    have : k = 0 := by omega
    simp [this] at hl

end OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2_H2_R2

