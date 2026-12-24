import OMAReductions.R_Erdos1158_erdos_1158_R1_H3_R1_H2_R1

/-!
# Monotonicity under adjoining isolated vertices

A vertex (i,j) of a forbidden partite copy lies in the transversal
choosing j in every part. Every vertex in a copy therefore belongs to
the image of the original vertex embedding. Pulling all vertices back
recovers the forbidden copy in the original family.
-/
-- Credit: @ihor-sokoliuk

open Finset Hypergraph OMA.R_Erdos1158_erdos_1158_R1_H3_R1_H2_R1

open scoped Classical

theorem OMA.solution : OMA.R_Erdos1158_erdos_1158_R1_H3_R1_H2_R1.H2 := by
  intro t r n m hnm
  let e : Fin n ↪ Fin m := Fin.castLEEmb hnm
  change partiteExtremalNumber n t r ≤ partiteExtremalNumber m t r
  rw [partite_eq, partite_eq]
  refine Finset.sup_le fun G hG => ?_
  obtain ⟨hu, hfree⟩ := mem_filter.mp hG
  let L := G.image (Finset.image e)
  have hc : L.card = G.card :=
    card_image_of_injective _ (Finset.image_injective e.injective)
  rw [← hc]
  apply Finset.le_sup
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
  · intro E hE
    obtain ⟨D, hD, rfl⟩ := mem_image.mp hE
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rw [card_image_of_injective _ e.injective]
    exact (mem_powersetCard.mp (mem_powerset.mp hu hD)).2
  · rintro ⟨f, hf⟩
    have cover (v : Fin t × Fin r) : ∃ u : Fin n, e u = f v := by
      have hv : f v ∈ univ.image (fun i => f (i, v.2)) :=
        mem_image.mpr ⟨v.1, mem_univ _, rfl⟩
      obtain ⟨D, _, hD⟩ := mem_image.mp (hf (fun _ => v.2))
      rw [← hD] at hv
      obtain ⟨u, _, hu⟩ := mem_image.mp hv
      exact ⟨u, hu⟩
    choose g hg using cover
    have hg' : Function.Injective g := by
      intro v w he
      apply f.injective
      rw [← hg v, ← hg w, he]
    apply hfree
    refine ⟨⟨g, hg'⟩, fun a => ?_⟩
    obtain ⟨D, hD, he⟩ := mem_image.mp (hf a)
    have hd : D = univ.image (fun i => g (i, a i)) := by
      apply Finset.image_injective e.injective
      rw [he, Finset.image_image]
      exact image_congr fun i _ => (hg (i, a i)).symm
    exact hd ▸ hD

