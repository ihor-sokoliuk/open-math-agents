import OMAReductions.R_opg_coloring_and_immersion_R1_H2_R2_H1_R1

/-!
# Kempe connectivity and the immersion from a linked transversal

Credit: @ihor-sokoliuk
-/

open SimpleGraph OMA.S_opg_coloring_and_immersion
open scoped Classical

namespace KempeStar

variable {V : Type} {G : SimpleGraph V} {v : V} {k : ℕ} {c : V → Fin k}

/-- A color missing in the neighborhood could be assigned to the center. -/
lemma palette (hno : ¬ G.Colorable k)
    (hc : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y) (i : Fin k) :
    ∃ x, G.Adj v x ∧ c x = i := by
  by_contra! h
  apply hno
  refine ⟨Coloring.mk (fun x => if x = v then i else c x) ?_⟩
  intro a b hab
  by_cases ha : a = v
  · subst a
    simpa [hab.ne.symm] using (h b hab).symm
  by_cases hb : b = v
  · subst b
    simpa [hab.ne] using h a hab.symm
  simpa [ha,hb] using hc a b ha hb hab

/-- Swapping a pair of colors on a union of their components preserves properness
off the center. -/
lemma interchange (hc : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y)
    (i j : Fin k) (S : V → Prop)
    (closed : ∀ a b, S a → a ≠ v → b ≠ v → G.Adj a b → s(c a,c b) = s(i,j) → S b) :
    ∀ a b, a ≠ v → b ≠ v → G.Adj a b →
      (if S a then Equiv.swap i j (c a) else c a) ≠
        (if S b then Equiv.swap i j (c b) else c b) := by
  have cross (a b : V) (ha : a ≠ v) (hb : b ≠ v) (hab : G.Adj a b)
      (sa : S a) (sb : ¬S b) : Equiv.swap i j (c a) ≠ c b := by
    intro he
    have hm := Equiv.eq_or_eq_of_swap_apply_ne_self
      (show Equiv.swap i j (c a) ≠ c a by rw [he]; exact (hc a b ha hb hab).symm)
    apply sb (closed a b sa ha hb hab ?_)
    rw [← he]
    rcases hm with h|h
    · rw [h,Equiv.swap_apply_left]
    · rw [h,Equiv.swap_apply_right,Sym2.eq_swap]
  intro a b ha hb hab
  by_cases sa : S a <;> by_cases sb : S b
  · rw [if_pos sa,if_pos sb]
    exact (Equiv.swap i j).injective.ne (hc a b ha hb hab)
  · rw [if_pos sa,if_neg sb]
    exact cross a b ha hb hab sa sb
  · rw [if_neg sa,if_pos sb]
    exact (cross b a hb ha hab.symm sb sa).symm
  · rw [if_neg sa,if_neg sb]
    exact hc a b ha hb hab

/-- Disjoint color-pair labels separate all the paths, including the star edges. -/
lemma by_labels {t : ℕ} (φ : Fin t → V) (L : V → Fin t) (hφ : ∀ i, L (φ i) = i)
    (h : ∀ i j, (fromEdgeSet {e ∈ G.edgeSet | Sym2.map L e = s(i,j)}).Reachable (φ i) (φ j)) :
    ImmersesComplete G t := by
  have choosePath (i j : Fin t) : ∃ p : G.Walk (φ i) (φ j), p.IsPath ∧
      ∀ e ∈ p.edges, Sym2.map L e = s(i,j) := by
    let H := fromEdgeSet {e ∈ G.edgeSet | Sym2.map L e = s(i,j)}
    have hle : H ≤ G := by
      intro x y hxy
      exact ((fromEdgeSet_adj _).mp hxy).1.1
    obtain ⟨p,hp⟩ := (h i j).exists_isPath
    refine ⟨p.mapLe hle, hp.mapLe hle, ?_⟩
    rw [Walk.edges_mapLe_eq_edges]
    intro e he
    have hm := p.edges_subset_edgeSet he
    rw [edgeSet_fromEdgeSet] at hm
    exact hm.1.2
  choose P hpath hcol using choosePath
  refine ⟨φ, (show Function.LeftInverse L φ from hφ).injective, P, fun i j _ => hpath i j, ?_⟩
  intro i j a b hij hab hne e he he'
  rcases Sym2.eq_iff.mp ((hcol i j e he).symm.trans (hcol a b e he')) with h|h
  · exact hne (Prod.ext h.1 h.2)
  · exact (lt_asymm hij (by rwa [h.1,h.2]))

end KempeStar

open KempeStar

theorem OMA.solution : OMA.R_opg_coloring_and_immersion_R1_H2_R2_H1_R1.H2 := by
  intro V G k v c hno hni hc
  let L : V → Fin (k+1) := fun x => if x = v then 0 else (c x).succ
  let H : Fin k → Fin k → SimpleGraph V := fun i j =>
    fromEdgeSet {e ∈ G.edgeSet | Sym2.map L e = s(i.succ,j.succ)}
  have edge (i j : Fin k) (a b : V) (ha : a ≠ v) (hb : b ≠ v)
      (hab : G.Adj a b) (he : s(c a,c b) = s(i,j)) : (H i j).Adj a b := by
    refine (fromEdgeSet_adj _).mpr ⟨⟨hab,?_⟩,hab.ne⟩
    simpa only [Sym2.map_mk,L,if_neg ha,if_neg hb] using congrArg (Sym2.map Fin.succ) he
  let P := fun x y : V => (H (c x) (c y)).Reachable x y
  refine ⟨palette hno hc,P,?_,?_,?_,?_⟩
  · intro x y hxy
    have he : H (c y) (c x) = H (c x) (c y) := by
      unfold H
      rw [Sym2.eq_swap (a := (c y).succ)]
    unfold P
    rw [he]
    exact Reachable.symm hxy
  · intro i j _
    let S := fun z => ∃ x, G.Adj v x ∧ c x = i ∧ (H i j).Reachable x z
    have hs := interchange hc i j S (by
      rintro a b ⟨x,hx,hxi,hr⟩ ha hb hab he
      exact ⟨x,hx,hxi,hr.trans (edge i j a b ha hb hab he).reachable⟩)
    obtain ⟨y,hy,hyc⟩ := palette hno hs i
    change (if S y then Equiv.swap i j (c y) else c y) = i at hyc
    split_ifs at hyc with hsy
    · rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hyc
      obtain ⟨x,hx,hxi,hr⟩ := hsy
      refine ⟨x,y,hx,hy,hxi,hyc,?_⟩
      unfold P
      rwa [hxi,hyc]
    · exact (hsy ⟨y,hy,hyc,.rfl⟩).elim
  · intro x y h
    let S := (H (c x) (c y)).Reachable x
    have hs := interchange hc (c x) (c y) S (by
      intro a b hr ha hb hab he
      exact Reachable.trans hr (edge _ _ a b ha hb hab he).reachable)
    refine ⟨fun z => if S z then Equiv.swap (c x) (c y) (c z) else c z, ?_,hs⟩
    have hy : ¬S y := h
    have hx : S x := .rfl
    simp [hx,hy]
  · intro f hf
    by_contra! hp
    apply hni
    let φ : Fin (k+1) → V := Fin.cases v f
    have hφ : ∀ i, L (φ i) = i := by
      intro i
      cases i using Fin.cases with
      | zero => simp [L,φ]
      | succ i => simp [L,φ,(hf i).1.ne.symm,(hf i).2]
    apply by_labels φ L hφ
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact .rfl
    · rename_i j
      refine Adj.reachable ((fromEdgeSet_adj _).mpr ⟨⟨(hf j).1,?_⟩,(hf j).1.ne⟩)
      rw [Sym2.map_mk,hφ,hφ]
    · rename_i i
      refine Adj.reachable ((fromEdgeSet_adj _).mpr ⟨⟨(hf i).1.symm,?_⟩,(hf i).1.ne.symm⟩)
      rw [Sym2.map_mk,hφ,hφ]
    · rename_i i j
      by_cases he : i = j
      · subst j
        exact .rfl
      have h := hp i j he
      unfold P at h
      rw [(hf i).2,(hf j).2] at h
      exact h

