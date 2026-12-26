import OMAReductions.R_opg_coloring_and_immersion_R1_H2_R2
import Mathlib

/-!
# A local obstruction to complete immersions at low-degree vertices

Credit: @ihor-sokoliuk
Root formulation by @shc261392.
Parent reduction opg-coloring-and-immersion.R1.H2.R2 by @zxcipo753.
Source: https://github.com/lefttosolve2/open-math-agents/pull/282093
-/

namespace OMA.R_opg_coloring_and_immersion_R1_H2_R2_H1_R1

open OMA.S_opg_coloring_and_immersion SimpleGraph Finset
open scoped Classical

/-- The remaining critical case. In the complement on each neighborhood of size t,
some nonempty symmetric relation has every edge internal to a four-vertex path. -/
def H1 : Prop := ∀ (t : ℕ), 8 ≤ t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (t : ℕ∞) ≤ G.chromaticNumber →
    G.CliqueFree t →
    (∀ v : V, ∃ w : V, G.Adj v w) →
    (∀ u v : V, G.Adj u v → (G.deleteEdges {s(u, v)}).Colorable (t - 1)) →
    (∀ u v w : V, G.Adj u v → G.Adj v w → u ≠ w → ¬ G.Adj u w →
      (SimpleGraph.fromEdgeSet ((G.edgeSet \ {s(u, v), s(v, w)}) ∪ {s(u, w)})).Colorable (t - 1)) →
    (∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      t - 1 ≤ ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
    (∃ v : V, ((univ : Finset V).filter (G.Adj v)).card < 11 * t + 7) →
    (∀ v, t ≤ (univ.filter (G.Adj v)).card) →
    (∀ v, (univ.filter (G.Adj v)).card = t →
      ∃ R : V → V → Prop, (∃ a b, R a b) ∧
        (∀ a b, R a b → G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ ¬G.Adj a b ∧ R b a) ∧
        (∀ a b, R a b → ∃ x y, R a x ∧ R b y ∧ x ≠ b ∧ y ≠ a ∧ x ≠ y)) →
    ImmersesComplete G t

/-- Kempe connectivity off the center. Each pair of colors has a linked pair of
representatives. Unlinked pairs can be made monochromatic by recoloring, and in the
absence of an immersion no transversal has all of its pairs linked. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (k : ℕ) (v : V) (c : V → Fin k),
    (¬ G.Colorable k) → (¬ ImmersesComplete G (k+1)) →
    (∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y) →
    (∀ i, ∃ x, G.Adj v x ∧ c x = i) ∧
    ∃ P : V → V → Prop, (∀ x y, P x y → P y x) ∧
      (∀ i j, i ≠ j → ∃ x y, G.Adj v x ∧ G.Adj v y ∧ c x = i ∧ c y = j ∧ P x y) ∧
      (∀ x y, ¬P x y → ∃ c' : V → Fin k, c' x = c' y ∧
        ∀ a b, a ≠ v → b ≠ v → G.Adj a b → c' a ≠ c' b) ∧
      (∀ f : Fin k → V, (∀ i, G.Adj v (f i) ∧ c (f i) = i) →
        ∃ i j, i ≠ j ∧ ¬P (f i) (f j))

variable {V : Type} {k : ℕ} {c : V → Fin k}

/-- A missing link between two chosen representatives requires a second
representative of some color. -/
lemma extra (N : Finset V) (P : V → V → Prop)
    (cover : ∀ i, ∃ x ∈ N, c x = i)
    (links : ∀ i j, i ≠ j → ∃ x y, x ∈ N ∧ y ∈ N ∧ c x = i ∧ c y = j ∧ P x y)
    (miss : ∀ f : Fin k → V, (∀ i, f i ∈ N ∧ c (f i) = i) →
      ∃ i j, i ≠ j ∧ ¬P (f i) (f j)) : k < N.card := by
  have he : N.image c = univ := eq_univ_of_forall (fun i => mem_image.mpr (cover i))
  have hcard : (N.image c).card = k := by simp [he]
  by_contra! h
  have hi := injOn_of_card_image_eq (le_antisymm card_image_le (h.trans_eq hcard.symm))
  choose f hf hcf using cover
  obtain ⟨i,j,hij,hn⟩ := miss f (fun i => ⟨hf i,hcf i⟩)
  obtain ⟨x,y,hx,hy,ex,ey,hxy⟩ := links i j hij
  have hx' : x = f i := hi hx (hf i) (ex.trans (hcf i).symm)
  have hy' : y = f j := hi hy (hf j) (ey.trans (hcf j).symm)
  exact hn (hx' ▸ hy' ▸ hxy)

/-- When there is just one extra vertex, omitting b leaves one representative per
color. The missing link has to involve a, and b must have the missing link. -/
lemma exclusive (N : Finset V) (hcard : N.card = k + 1) (P : V → V → Prop)
    (cover : ∀ i, ∃ x ∈ N, c x = i)
    (sym : ∀ x y, P x y → P y x)
    (links : ∀ i j, i ≠ j → ∃ x y, x ∈ N ∧ y ∈ N ∧ c x = i ∧ c y = j ∧ P x y)
    (miss : ∀ f : Fin k → V, (∀ i, f i ∈ N ∧ c (f i) = i) →
      ∃ i j, i ≠ j ∧ ¬P (f i) (f j))
    (a b : V) (ha : a ∈ N) (hb : b ∈ N) (hab : a ≠ b) (hc : c a = c b) :
    ∃ x ∈ N, x ≠ a ∧ x ≠ b ∧ ¬P a x ∧ P b x := by
  have cover' (i : Fin k) : ∃ x ∈ N.erase b, c x = i := by
    obtain ⟨x,hx,ex⟩ := cover i
    by_cases h : x = b
    · subst x
      exact ⟨a,mem_erase.mpr ⟨hab,ha⟩,hc.trans ex⟩
    exact ⟨x,mem_erase.mpr ⟨h,hx⟩,ex⟩
  have he : (N.erase b).image c = univ := eq_univ_of_forall (fun i => mem_image.mpr (cover' i))
  have hi := injOn_of_card_image_eq
    (show ((N.erase b).image c).card = (N.erase b).card by
      rw [he,card_univ,Fintype.card_fin,card_erase_of_mem hb,hcard,Nat.add_sub_cancel])
  choose f hf hcf using cover'
  have hn (i : Fin k) : f i ∈ N := (mem_erase.mp (hf i)).2
  have alt (i : Fin k) (x : V) (hx : x ∈ N) (ex : c x = i) :
      x = f i ∨ x = b ∧ f i = a := by
    by_cases h : x = b
    · subst x
      exact Or.inr ⟨rfl,hi (hf i) (mem_erase.mpr ⟨hab,ha⟩)
        ((hcf i).trans (hc.trans ex).symm)⟩
    exact Or.inl (hi (mem_erase.mpr ⟨h,hx⟩) (hf i) (ex.trans (hcf i).symm))
  obtain ⟨i,j,hij,hfail⟩ := miss f (fun i => ⟨hn i,hcf i⟩)
  obtain ⟨x,y,hx,hy,ex,ey,hxy⟩ := links i j hij
  have hne : f i ≠ f j := fun h => hij ((hcf i).symm.trans ((congrArg c h).trans (hcf j)))
  rcases alt i x hx ex with rfl|⟨exb,hi'⟩ <;> rcases alt j y hy ey with rfl|⟨eyb,hj'⟩
  · exact (hfail hxy).elim
  · subst y
    rw [hj'] at hfail hne
    exact ⟨f i,hn i,hne,(mem_erase.mp (hf i)).1,fun h => hfail (sym _ _ h),sym _ _ hxy⟩
  · subst x
    rw [hi'] at hfail hne
    exact ⟨f j,hn j,hne.symm,(mem_erase.mp (hf j)).1,hfail,hxy⟩
  · exact (hne (hi'.trans hj'.symm)).elim

/-- With k+1 neighbors, record the pairs that can receive the same color
in some proper coloring away from the center. -/
lemma local_obstruction (kempe : H2) [Fintype V] (G : SimpleGraph V) (k : ℕ) (v : V)
    (hno : ¬ G.Colorable k) (hni : ¬ ImmersesComplete G (k+1))
    (hoff : ∃ c : V → Fin k, ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y) :
    k < (univ.filter (G.Adj v)).card ∧
    ((univ.filter (G.Adj v)).card = k + 1 →
      ∃ R : V → V → Prop, (∃ a b, R a b) ∧
        (∀ a b, R a b → G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ ¬G.Adj a b ∧ R b a) ∧
        (∀ a b, R a b → ∃ x y, R a x ∧ R b y ∧ x ≠ b ∧ y ≠ a ∧ x ≠ y)) := by
  let N := univ.filter (G.Adj v)
  have hn (x : V) : x ∈ N ↔ G.Adj v x := by simp [N]
  obtain ⟨c₀,hc₀⟩ := hoff
  have hdeg : k < N.card := by
    obtain ⟨hcov,P,_,hp,_,hm⟩ := kempe V G k v c₀ hno hni hc₀
    refine extra (c := c₀) N P ?_ ?_ ?_
    · simpa only [hn] using hcov
    · simpa only [hn] using hp
    · simpa only [hn] using hm
  refine ⟨hdeg,?_⟩
  intro hsz
  let R := fun a b => a ∈ N ∧ b ∈ N ∧ a ≠ b ∧
    ∃ c : V → Fin k, c a = c b ∧ ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y
  refine ⟨R,?_,?_,?_⟩
  · have hlt : (N.image c₀).card < N.card := (card_le_univ _).trans_lt (by simpa using hdeg)
    obtain ⟨a,ha,b,hb,hab,e⟩ := exists_ne_map_eq_of_card_image_lt hlt
    exact ⟨a,b,ha,hb,hab,c₀,e,hc₀⟩
  · rintro a b ⟨ha,hb,hab,c,e,hc⟩
    have hva := (hn a).mp ha
    have hvb := (hn b).mp hb
    exact ⟨hva,hvb,hab,fun h => hc a b hva.ne.symm hvb.ne.symm h e,
      hb,ha,hab.symm,c,e.symm,hc⟩
  · rintro a b ⟨ha,hb,hab,c,e,hc⟩
    obtain ⟨hcov,P,hs,hp,hswap,hm⟩ := kempe V G k v c hno hni hc
    have ex := exclusive (c := c) N hsz P (by simpa only [hn] using hcov) hs
      (by simpa only [hn] using hp) (by simpa only [hn] using hm)
    obtain ⟨x,hx,hxa,hxb,hax,hbx⟩ := ex a b ha hb hab e
    obtain ⟨y,hy,hyb,hya,hby,_⟩ := ex b a hb ha hab.symm e.symm
    exact ⟨x,y,⟨ha,hx,hxa.symm,hswap a x hax⟩,⟨hb,hy,hyb.symm,hswap b y hby⟩,
      hxb,hya,fun h => hby (h ▸ hbx)⟩

-- Credit: @zxcipo753 for the parent critical hypotheses and chromatic comparison.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/282093
theorem main : H1 → H2 → OMA.R_opg_coloring_and_immersion_R1_H2_R2.H1 := by
  intro residual kempe t ht V _ G hχ hcf hiso hdel hsplit hcut hsmall
  by_contra hni
  have hno : ¬ G.Colorable (t - 1) := by
    intro hc
    have : t ≤ t - 1 := by exact_mod_cast hχ.trans hc.chromaticNumber_le
    omega
  have hk : t - 1 + 1 = t := by omega
  have localData (v : V) := local_obstruction kempe G (t-1) v hno
    (by rwa [hk]) (by
      obtain ⟨w,hw⟩ := hiso v
      obtain ⟨c⟩ := hdel v w hw
      refine ⟨c,?_⟩
      intro x y hx hy hxy
      apply c.valid
      rw [deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff]
      exact ⟨hxy,fun h => h.elim (fun a => hx a.1) (fun b => hy b.2)⟩)
  apply hni
  apply residual t ht V G hχ hcf hiso hdel hsplit hcut hsmall
  · intro v
    have h := (localData v).1
    omega
  · intro v hv
    exact (localData v).2 (hv.trans hk.symm)

end OMA.R_opg_coloring_and_immersion_R1_H2_R2_H1_R1

