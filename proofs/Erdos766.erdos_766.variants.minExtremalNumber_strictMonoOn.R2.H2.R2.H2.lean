import OMAReductions.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2_H2_R2

/-!
Credit: @ihor-sokoliuk
The exchange argument generalizes the edge addition in the parent reduction
https://github.com/lefttosolve2/open-math-agents/pull/116052.
The distinguished defect gives disjoint families of injections, each
containing a full orbit under precomposition by automorphisms.
-/

open SimpleGraph
open scoped SimpleGraph

namespace MissingImage

lemma exchange {k n : ℕ} {B : SimpleGraph (Fin k)} {G : SimpleGraph (Fin n)}
    (ht : extremalNumber n B = G.edgeSet.ncard)
    (L T : Set (Sym2 (Fin n))) (hL : L ⊆ G.edgeSet)
    (hT : T ⊆ (⊤ : SimpleGraph (Fin n)).edgeSet \ G.edgeSet) (hcard : L.ncard < T.ncard) :
    ∃ f : Fin k ↪ Fin n, (B.map f).edgeSet ⊆ (G.edgeSet \ L) ∪ T := by
  classical
  let U := (G.edgeSet \ L) ∪ T
  have hu : U ⊆ (⊤ : SimpleGraph (Fin n)).edgeSet := by
    rintro x (hx|hx)
    · exact edgeSet_mono le_top hx.1
    · exact (hT hx).1
  have hd : Disjoint (G.edgeSet \ L) T :=
    Set.disjoint_left.mpr (fun _ hx hy => (hT hy).2 hx.1)
  let X := fromEdgeSet U
  have hx : X.edgeSet = U := by
    rw [show X = fromEdgeSet U from rfl, edgeSet_fromEdgeSet, sdiff_eq_left]
    exact Set.disjoint_left.mpr fun _ he => (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeSet (hu he)
  have hbig : B.IsContained X := by
    apply IsContained.of_extremalNumber_lt_card_edgeFinset
    rw [Fintype.card_fin, ht, ← Set.ncard_coe_finset, coe_edgeFinset, hx]
    dsimp only [U]
    rw [Set.ncard_union_eq hd]
    have := Set.ncard_sdiff_add_ncard_of_subset hL
    omega
  obtain ⟨f,hf⟩ := isContained_iff_exists_le_comap.mp hbig
  refine ⟨f, ?_⟩
  change (B.map f).edgeSet ⊆ U
  rw [← hx]
  exact edgeSet_mono ((map_le_iff_le_comap f B X).mpr hf)

lemma singleton_defect {k n : ℕ} {B : SimpleGraph (Fin k)} {G : SimpleGraph (Fin n)}
    (hb : B.Free G) (ht : extremalNumber n B = G.edgeSet.ncard)
    (x : Sym2 (Fin n)) (hx : x ∈ (⊤ : SimpleGraph (Fin n)).edgeSet \ G.edgeSet) :
    ∃ f : Fin k ↪ Fin n, (B.map f).edgeSet \ G.edgeSet = {x} := by
  obtain ⟨f,hf⟩ := exchange ht ∅ {x} (Set.empty_subset _) (Set.singleton_subset_iff.mpr hx) (by simp)
  refine ⟨f, Set.Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hy,hn⟩
    exact (hf hy).resolve_left (fun h => hn h.1)
  · refine Set.singleton_subset_iff.mpr ⟨?_, hx.2⟩
    by_contra h
    apply hb
    refine isContained_iff_exists_le_comap.mpr ⟨f, (map_le_iff_le_comap f B G).mp ?_⟩
    apply edgeSet_subset_edgeSet.mp
    intro y hy
    exact ((hf hy).resolve_right (fun he => h (Set.mem_singleton_iff.mp he ▸ hy))).1

lemma deletion_of_defect {k n : ℕ} {A B : SimpleGraph (Fin k)} {G : SimpleGraph (Fin n)}
    (ha : A.Free G) (f : Fin k ↪ Fin n) {x : Sym2 (Fin n)}
    (hf : (B.map f).edgeSet \ G.edgeSet = {x}) :
    ∃ d : B.edgeSet, A.Free (B.deleteEdges {d.val}) ∧
      (B.deleteEdges {d.val}).map f ≤ G ∧ f.sym2Map d.val ∉ G.edgeSet := by
  have hx : x ∈ (B.map f).edgeSet \ G.edgeSet := hf.symm ▸ Set.mem_singleton x
  obtain ⟨hmem, hn⟩ := hx
  rw [edgeSet_map] at hmem
  obtain ⟨d,hd,rfl⟩ := hmem
  have hle : (B.deleteEdges {d}).map f ≤ G := by
    apply edgeSet_subset_edgeSet.mp
    rw [edgeSet_map, edgeSet_deleteEdges]
    rintro _ ⟨y,⟨hy,hne⟩,rfl⟩
    by_contra h
    have hy' : f.sym2Map y ∈ (B.map f).edgeSet := by
      rw [edgeSet_map]
      exact Set.mem_image_of_mem _ hy
    have hz : f.sym2Map y ∈ (B.map f).edgeSet \ G.edgeSet := ⟨hy', h⟩
    rw [hf, Set.mem_singleton_iff] at hz
    exact hne (Set.mem_singleton_iff.mpr (f.sym2Map.injective hz))
  refine ⟨⟨d,hd⟩, ?_, hle, hn⟩
  intro hac
  exact ha (hac.trans (isContained_iff_exists_le_comap.mpr
    ⟨f,(map_le_iff_le_comap f _ G).mp hle⟩))

lemma map_automorphism {k n : ℕ} (B : SimpleGraph (Fin k))
    (f : Fin k ↪ Fin n) (σ : B ≃g B) :
    B.map (σ.toEquiv.toEmbedding.trans f) = B.map f := by
  have he : B.map σ.toEquiv.toEmbedding = B := by
    ext x y
    rw [map_adj]
    constructor
    · rintro ⟨u,v,huv,rfl,rfl⟩
      exact σ.map_rel_iff.mpr huv
    · intro h
      exact ⟨σ.symm x, σ.symm y, σ.symm.map_rel_iff.mpr h, σ.apply_symm_apply x, σ.apply_symm_apply y⟩
  change B.map (f ∘ σ.toEquiv.toEmbedding) = _
  rw [← SimpleGraph.map_map, he]

/-- In particular the orbit-weighted lower bound is at least the number of defects. -/
lemma automorphism_multiplier {k : ℕ} (B : SimpleGraph (Fin k)) (m : ℕ) :
    m ≤ m * Nat.card (B ≃g B) := by
  have hfin : Finite (B ≃g B) :=
    Finite.of_injective (fun σ : B ≃g B => σ.toEquiv) RelIso.toEquiv_injective
  exact Nat.le_mul_of_pos_right m (Nat.card_pos_iff.mpr ⟨⟨SimpleGraph.Iso.refl⟩, hfin⟩)

lemma orbit_bound {k n : ℕ} (B : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n))
    (P : (Fin k ↪ Fin n) → Prop)
    (hmiss : ∀ x ∈ (⊤ : SimpleGraph (Fin n)).edgeSet \ G.edgeSet,
      ∃ f : Fin k ↪ Fin n, (B.map f).edgeSet \ G.edgeSet = {x})
    (hP : ∀ (f : Fin k ↪ Fin n) (x : Sym2 (Fin n)),
      (B.map f).edgeSet \ G.edgeSet = {x} → P f) :
    (n.choose 2 - G.edgeSet.ncard) * Nat.card (B ≃g B) ≤ {f | P f}.ncard := by
  classical
  let M := (⊤ : SimpleGraph (Fin n)).edgeSet \ G.edgeSet
  have hcard : Nat.card M = n.choose 2 - G.edgeSet.ncard := by
    have htop := card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    rw [← Set.ncard_coe_finset, coe_edgeFinset, Fintype.card_fin] at htop
    rw [Nat.card_coe_set_eq]
    unfold M
    rw [Set.ncard_sdiff (edgeSet_mono (show G ≤ ⊤ from le_top)), htop]
  have hex : ∀ x : M, ∃ f : Fin k ↪ Fin n, (B.map f).edgeSet \ G.edgeSet = {x.val} :=
    fun x => hmiss _ x.property
  choose f hf using hex
  let g (x : M) (σ : B ≃g B) := σ.toEquiv.toEmbedding.trans (f x)
  have hg (x : M) (σ : B ≃g B) : (B.map (g x σ)).edgeSet \ G.edgeSet = {x.val} := by
    unfold g
    rw [map_automorphism, hf]
  let j : M × (B ≃g B) → {i | P i} :=
    fun z => ⟨g z.1 z.2, hP _ _ (hg z.1 z.2)⟩
  have hj : Function.Injective j := by
    rintro ⟨x,σ⟩ ⟨y,τ⟩ he
    have hh : g x σ = g y τ := congrArg Subtype.val he
    have hx := hg x σ
    rw [hh, hg] at hx
    have heq : y = x := Subtype.ext (Set.singleton_injective hx)
    subst y
    congr 1
    apply RelIso.toEquiv_injective
    apply Equiv.ext
    intro i
    have hi := congrArg (fun u : Fin k ↪ Fin n => u i) hh
    exact (f x).injective hi
  have h := Nat.card_le_card_of_injective j hj
  rw [Nat.card_prod, hcard] at h
  exact h

end MissingImage

open MissingImage

theorem OMA.solution : OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R2_H2_R2.H2 := by
  intro k n A B G ha hb ht M P
  have hm := singleton_defect hb ht
  have hp : ∀ (f : Fin k ↪ Fin n) (x : Sym2 (Fin n)),
      (B.map f).edgeSet \ G.edgeSet = {x} → P f := fun f _ h => deletion_of_defect ha f h
  refine ⟨?_, orbit_bound B G P hm hp, exchange ht⟩
  intro x hx
  obtain ⟨f,hf⟩ := hm x hx
  exact ⟨f,hp f x hf,hf⟩

