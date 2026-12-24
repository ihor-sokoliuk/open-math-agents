import OMAReductions.R_arxiv_1810_06660_R2
import Mathlib

/-!
# A balanced cut condition after the last matching deletion

Credit: @ihor-sokoliuk

For order 2r, peel down to degree r, then choose the last matching
carefully. The graph left at degree r - 1 has at least r - 2 edges across
every balanced cut. When r is odd the cut size is even, so the bound
excludes balanced overfull sets. The cut sums below count both directions.
-/

namespace OMA.R_arxiv_1810_06660_R2_H1_R2

open Finset SimpleGraph

/-- The remaining edge coloring problem at degree one below half the
order, with a lower bound on every balanced cut. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    16 ≤ n → n = 2 * r → H.IsRegularOfDegree (r - 1) →
    (∀ s : Fin n → Bool, (∀ b, (univ.filter fun x ↦ s x = b).card = r) →
      2 * (r - 2) ≤ ∑ x, ((H.neighborFinset x).filter fun y ↦ s y ≠ s x).card) →
    H.lineGraph.Colorable (r - 1)

/-- The half-order minimum degree threshold for a perfect matching.
The matching is represented by an involution with adjacent partners. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    n = 2 * r → (∀ x, r ≤ G.degree x) →
    ∃ f : Fin n → Fin n, Function.Involutive f ∧ ∀ x, G.Adj x (f x)

variable {n r : ℕ}

lemma split_rows (s : Fin n → Bool) (F : Fin n → ℕ) :
    (∑ x ∈ univ.filter (fun z ↦ s z = true), F x) +
    (∑ x ∈ univ.filter (fun z ↦ s z = false), F x) = ∑ x, F x := by
  simpa using sum_filter_add_sum_filter_not (s := univ) (fun z ↦ s z = true) F

lemma mix_side (s t : Fin n → Bool) (b : Bool)
    (hs : ∀ a, (univ.filter fun x ↦ s x = a).card = r)
    (ht : ∀ a, (univ.filter fun x ↦ t x = a).card = r)
    (mix : ∃ x y, s x = s y ∧ t x ≠ t y) :
    2 * (r - 1) ≤ ∑ x ∈ univ.filter (fun z ↦ s z = b),
      (univ.filter fun y ↦ s y = s x ∧ t y ≠ t x).card := by
  let S := univ.filter fun x ↦ s x = b
  let A := S.filter fun x ↦ t x = true
  let B := S.filter fun x ↦ ¬ t x = true
  have hsum : A.card + B.card = r :=
    (card_filter_add_card_filter_not (s := S) (fun x ↦ t x = true)).trans (hs b)
  have nonconstant (a : Bool) (h : ∀ x ∈ S, t x = a) : False := by
    have heq : S = univ.filter fun x ↦ t x = a := by
      apply eq_of_subset_of_card_le
      · exact fun x hx ↦ mem_filter.mpr ⟨mem_univ _, h x hx⟩
      · exact (ht a).trans_le (hs b).symm.le
    have iff (x : Fin n) : s x = b ↔ t x = a := by
      simpa [S] using (show x ∈ S ↔ x ∈ univ.filter (fun z ↦ t z = a) by rw [heq])
    obtain ⟨x, y, hx, hy⟩ := mix
    have hxy := (iff x).symm.trans ((by rw [hx] : s x = b ↔ s y = b).trans (iff y))
    cases a <;> cases h1 : t x <;> cases h2 : t y <;> simp_all
  have ha : 0 < A.card := by
    by_contra! h
    apply nonconstant false
    intro x hx
    by_cases e : t x = true
    · have : x ∈ A := mem_filter.mpr ⟨hx, e⟩
      exact False.elim (h.not_gt (card_pos.mpr ⟨x, this⟩))
    · simpa using e
  have hb : 0 < B.card := by
    by_contra! h
    apply nonconstant true
    intro x hx
    by_contra e
    exact h.not_gt (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, e⟩⟩)
  let F (x : Fin n) := (univ.filter fun y ↦ s y = s x ∧ t y ≠ t x).card
  have a1 : A.card * B.card ≤ ∑ x ∈ A, F x := by
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx ↦ card_le_card ?_
    intro y hy
    simp only [A, B, S, mem_filter, mem_univ, true_and] at hx hy ⊢
    exact ⟨hy.1.trans hx.1.symm, fun e ↦ hy.2 (e.trans hx.2)⟩
  have b1 : B.card * A.card ≤ ∑ x ∈ B, F x := by
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx ↦ card_le_card ?_
    intro y hy
    simp only [A, B, S, mem_filter, mem_univ, true_and] at hx hy ⊢
    exact ⟨hy.1.trans hx.1.symm, fun e ↦ hx.2 (e.symm.trans hy.2)⟩
  change _ ≤ ∑ x ∈ S, F x
  rw [← sum_filter_add_sum_filter_not S (fun x ↦ t x = true)]
  apply le_trans _ (add_le_add a1 b1)
  have hp : A.card + B.card ≤ A.card * B.card + 1 := by
    nlinarith
  rw [Nat.mul_comm B.card]
  omega

lemma mix_row (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hr : 1 ≤ r)
    (reg : H.IsRegularOfDegree (r - 1)) (s t : Fin n → Bool)
    (ht : ∀ a, (univ.filter fun x ↦ t x = a).card = r) (x : Fin n) :
    (univ.filter fun y ↦ s y = s x ∧ t y ≠ t x).card ≤
      (univ.filter fun y ↦ s y = s x ∧ x ≠ y ∧ ¬ H.Adj x y).card +
      (univ.filter fun y ↦ t y = t x ∧ x ≠ y ∧ ¬ H.Adj x y).card := by
  let A := univ.filter fun y ↦ s y = s x ∧ t y ≠ t x
  let B := univ.filter fun y ↦ t y = t x
  let N := insert x (H.neighborFinset x)
  let D (u : Fin n → Bool) := univ.filter fun y ↦ u y = u x ∧ x ≠ y ∧ ¬ H.Adj x y
  have hdis : Disjoint A B := by
    exact disjoint_left.mpr fun _ ha hb ↦ (mem_filter.mp ha).2.2 (mem_filter.mp hb).2
  have hsub : A ∪ B ⊆ N ∪ (D s ∪ D t) := by
    intro y hy
    by_cases h : y = x ∨ H.Adj x y
    · exact mem_union_left _ (by simpa [N] using h)
    push Not at h
    apply mem_union_right
    rcases mem_union.mp hy with h' | h'
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h').2.1,
        Ne.symm h.1, h.2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h').2,
        Ne.symm h.1, h.2⟩)
  have hn : N.card = r := by
    unfold N
    rw [card_insert_of_notMem (H.notMem_neighborFinset_self x),
      H.card_neighborFinset_eq_degree, reg x]
    omega
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le (D s) (D t)) _))
  rw [card_union_of_disjoint hdis, hn, show B.card = r from ht _] at hcard
  change A.card ≤ (D s).card + (D t).card
  omega

lemma two_cuts (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hr : 1 ≤ r)
    (reg : H.IsRegularOfDegree (r - 1)) (s t : Fin n → Bool)
    (hs : ∀ a, (univ.filter fun x ↦ s x = a).card = r)
    (ht : ∀ a, (univ.filter fun x ↦ t x = a).card = r)
    (mix : ∃ x y, s x = s y ∧ t x ≠ t y) :
    4 * (r - 1) ≤
      (∑ x, (univ.filter fun y ↦ s y = s x ∧ x ≠ y ∧ ¬ H.Adj x y).card) +
      (∑ x, (univ.filter fun y ↦ t y = t x ∧ x ≠ y ∧ ¬ H.Adj x y).card) := by
  rw [← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum fun x _ ↦ mix_row H hr reg s t ht x)
  rw [← split_rows s]
  refine le_trans ?_ (add_le_add (mix_side s t true hs ht mix) (mix_side s t false hs ht mix))
  omega

lemma partners (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin n) (hf : Function.Involutive f) (s : Fin n → Bool)
    (bad : (∑ x, (univ.filter fun y ↦ s y = s x ∧ x ≠ y ∧ ¬ G.Adj x y).card) + 4 <
      (univ.filter fun x ↦ s x ≠ s (f x)).card) :
    ∃ x y, s x ≠ s (f x) ∧ s y ≠ s (f y) ∧ s x = s y ∧ G.Adj x y ∧ G.Adj (f x) (f y) := by
  let D := univ.filter fun x ↦ s x ≠ s (f x)
  let A (x : Fin n) := univ.filter fun y ↦ s y = s x ∧ x ≠ y ∧ ¬ G.Adj x y
  change (∑ x, (A x).card) + 4 < D.card at bad
  have cheap : ∃ x ∈ D, (A x).card + (A (f x)).card ≤ 1 := by
    by_contra! none
    have eq : (∑ x, (A (f x)).card) = ∑ x, (A x).card :=
      Fintype.sum_bijective f hf.bijective _ _ (fun _ ↦ rfl)
    have h : (∑ _ ∈ D, (2 : ℕ)) ≤ ∑ x, ((A x).card + (A (f x)).card) := by
      apply le_trans (b := ∑ x ∈ D, ((A x).card + (A (f x)).card))
      · exact sum_le_sum fun x hx ↦ none x hx
      · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
    rw [sum_const, smul_eq_mul, sum_add_distrib, eq] at h
    omega
  obtain ⟨x, hx, hc⟩ := cheap
  have hsx := (mem_filter.mp hx).2
  let W := insert x (A x ∪ (A (f x)).image f)
  by_contra! none
  have hW (y : Fin n) (hy : s y ≠ s (f y)) (he : s x = s y) : y ∈ W := by
    by_cases heq : y = x
    · exact mem_insert.mpr (Or.inl heq)
    refine mem_insert.mpr (Or.inr ?_)
    by_cases adj : G.Adj x y
    · have he' : s (f y) = s (f x) := by
        rw [he] at hsx
        cases h : s y <;> cases h1 : s (f y) <;> cases h2 : s (f x) <;>
          simp [h, h1, h2] at hy hsx ⊢
      exact mem_union_right _ (mem_image.mpr ⟨f y, mem_filter.mpr ⟨mem_univ _, he',
        hf.injective.ne (Ne.symm heq), none x y hsx hy he adj⟩, hf y⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, he.symm, Ne.symm heq, adj⟩)
  have hsub : D ⊆ W ∪ W.image f := by
    intro y hy
    have hs := (mem_filter.mp hy).2
    by_cases he : s x = s y
    · exact mem_union_left _ (hW y hs he)
    · have e : s x = s (f y) := by
        cases h : s y <;> cases h1 : s (f y) <;> cases h2 : s x <;>
          simp [h, h1, h2] at hs he ⊢
      exact mem_union_right _ (mem_image.mpr ⟨f y, hW (f y) (by rw [hf y]; exact hs.symm) e, hf y⟩)
  have hcards : W.card ≤ 2 := by
    have h1 : W.card ≤ (A x ∪ (A (f x)).image f).card + 1 := card_insert_le _ _
    have h2 := card_union_le (A x) ((A (f x)).image f)
    have h3 : ((A (f x)).image f).card ≤ (A (f x)).card := card_image_le
    omega
  have hlast := (card_le_card hsub).trans (card_union_le _ _)
  have : (W.image f).card ≤ W.card := card_image_le
  omega

lemma exchange (G : SimpleGraph (Fin n))
    (f : Fin n → Fin n) (hf : Function.Involutive f) (ha : ∀ x, G.Adj x (f x))
    (s : Fin n → Bool) {x y : Fin n} (hx : s x ≠ s (f x)) (hy : s y ≠ s (f y))
    (he : s x = s y) (hxy : G.Adj x y) (hff : G.Adj (f x) (f y)) :
    ∃ g : Fin n → Fin n, Function.Involutive g ∧ (∀ a, G.Adj a (g a)) ∧
      (univ.filter fun a ↦ s a = s (g a)).card =
      (univ.filter fun a ↦ s a = s (f a)).card + 4 := by
  have e : s (f x) = s (f y) := by
    rw [he] at hx
    cases h : s y <;> cases h1 : s (f y) <;> cases h2 : s (f x) <;>
      simp [h, h1, h2] at hx hy ⊢
  have h1 := (ha x).ne
  have h2 := (ha y).ne
  have h3 : x ≠ f y := fun h ↦ hy (he.symm.trans (congrArg s h))
  have h4 : y ≠ f x := fun h ↦ hx (he.trans (congrArg s h))
  have h5 := hxy.ne
  have h6 := hff.ne
  let B : Finset (Fin n) := {x, y, f x, f y}
  let g (a : Fin n) := if a = x then y else if a = y then x else
    if a = f x then f y else if a = f y then f x else f a
  have gx : g x = y := by simp [g]
  have gy : g y = x := by simp [g, h5.symm]
  have gfx : g (f x) = f y := by simp [g, h1.symm, h4.symm]
  have gfy : g (f y) = f x := by simp [g, h3.symm, h2.symm, h6.symm]
  have other (a : Fin n) (ha : a ∉ B) : g a = f a := by
    simp only [B, mem_insert, mem_singleton, not_or] at ha
    simp [g, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro a
    by_cases h : a ∈ B
    · simp only [B, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [gx, gy, gfx, gfy]
    · have h' : f a ∉ B := by
        intro hfa
        apply h
        rw [← hf a]
        simp only [B, mem_insert, mem_singleton] at hfa ⊢
        rcases hfa with hfa | hfa | hfa | hfa <;> rw [hfa] <;> simp [hf _]
      rw [other a h, other _ h', hf a]
  · intro a
    by_cases h : a ∈ B
    · simp only [B, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp only [gx, gy, gfx, gfy]
      · exact hxy
      · exact hxy.symm
      · exact hff
      · exact hff.symm
    · rw [other a h]
      exact ha a
  · let A := univ.filter fun a ↦ s a = s (f a)
    have hb : B.card = 4 := by simp [B, h1, h2, h3, h4, h5, h6]
    have hinside (a : Fin n) (h : a ∈ B) : a ∉ A ∧ s a = s (g a) := by
      simp only [B, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;>
        simp [A, hf _, gx, gy, gfx, gfy, hy, hy.symm, he, e]
    have dis : Disjoint A B := disjoint_left.mpr fun _ hA hB ↦ (hinside _ hB).1 hA
    have heq : (univ.filter fun a ↦ s a = s (g a)) = A ∪ B := by
      ext a
      by_cases h : a ∈ B
      · simp [h, (hinside a h).2]
      · simp [h, other a h, A]
    rw [heq, card_union_of_disjoint dis, hb]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3cdddb8a9d3b2c9c221d438f331480fbcab5d01f/reductions/arxiv-1810.06660.R1.H1.R1.H1.R1.lean (via LTS Wiki)
-- Credit: @ordinarybob
/-- Extend a coloring along a partner involution. The fresh last value is
reserved exactly for the removed edges. -/
lemma restore {k : ℕ} (G H : SimpleGraph (Fin n)) (f : Fin n → Fin n)
    (edge : ∀ x y, H.Adj x y ↔ G.Adj x y ∧ y ≠ f x)
    (col : H.lineGraph.Colorable k) : G.lineGraph.Colorable (k + 1) := by
  classical
  obtain ⟨c⟩ := col
  let paint (e : G.edgeSet) : Fin (k+1) :=
    if he : e.val∈H.edgeSet then (c ⟨e.val,he⟩).castSucc else Fin.last k
  refine ⟨Coloring.mk paint ?_⟩
  intro a b ab
  obtain ⟨ne,v,va,vb⟩ := lineGraph_adj_iff_exists.mp ab
  by_cases ha : a.val∈H.edgeSet <;> by_cases hb : b.val∈H.edgeSet
  · have aa : H.lineGraph.Adj ⟨a.val,ha⟩ ⟨b.val,hb⟩ :=
      lineGraph_adj_iff_exists.mpr ⟨fun e => ne (Subtype.ext (congrArg (fun w : H.edgeSet => w.val) e)),v,va,vb⟩
    simp only [paint,dif_pos ha,dif_pos hb]
    exact (Fin.castSucc_injective _).ne (c.valid aa)
  · simp [paint,ha,hb,Fin.castSucc_ne_last]
  · simp [paint,ha,hb,Ne.symm (Fin.castSucc_ne_last _)]
  · obtain ⟨x, hx⟩ := Sym2.mem_iff_exists.mp va
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp vb
    have ha' := a.prop
    have hb' := b.prop
    rw [hx, G.mem_edgeSet] at ha'
    rw [hy, G.mem_edgeSet] at hb'
    rw [hx, H.mem_edgeSet, edge] at ha
    rw [hy, H.mem_edgeSet, edge] at hb
    have ex : x = f v := Classical.byContradiction fun h ↦ ha ⟨ha', h⟩
    have ey : y = f v := Classical.byContradiction fun h ↦ hb ⟨hb', h⟩
    exact (ne (Subtype.ext (by rw [hx, hy, ex, ey]))).elim

lemma deletion {k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree k)
    (f : Fin n → Fin n) (hf : Function.Involutive f) (ha : ∀ x, G.Adj x (f x)) :
    ∃ H : SimpleGraph (Fin n), ∃ _ : DecidableRel H.Adj,
      H.IsRegularOfDegree (k - 1) ∧ ∀ x y, H.Adj x y ↔ G.Adj x y ∧ y ≠ f x := by
  let H : SimpleGraph (Fin n) :=
    { Adj := fun x y ↦ G.Adj x y ∧ y ≠ f x
      symm := ⟨fun x y h ↦ ⟨h.1.symm, fun e ↦ h.2 (by rw [e, hf y])⟩⟩
      loopless := ⟨fun _ h ↦ h.1.ne rfl⟩ }
  let : DecidableRel H.Adj := fun x y ↦ inferInstanceAs (Decidable (G.Adj x y ∧ y ≠ f x))
  refine ⟨H, inferInstance, ?_, fun _ _ ↦ Iff.rfl⟩
  intro x
  have hne : H.neighborFinset x = (G.neighborFinset x).erase (f x) := by
    ext y
    rw [mem_neighborFinset, mem_erase, mem_neighborFinset]
    exact and_comm
  rw [← card_neighborFinset_eq_degree, hne, card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (ha x)),
    card_neighborFinset_eq_degree, reg x]

lemma score (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : Fin n → Fin n) (ha : ∀ x, G.Adj x (f x))
    (edge : ∀ x y, H.Adj x y ↔ G.Adj x y ∧ y ≠ f x) (s : Fin n → Bool) :
    (∑ x, (univ.filter fun y ↦ s y = s x ∧ x ≠ y ∧ ¬ H.Adj x y).card) =
      (∑ x, (univ.filter fun y ↦ s y = s x ∧ x ≠ y ∧ ¬ G.Adj x y).card) +
      (univ.filter fun x ↦ s x = s (f x)).card := by
  rw [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  let B (R : SimpleGraph (Fin n)) [DecidableRel R.Adj] :=
    univ.filter fun y ↦ s y = s x ∧ x ≠ y ∧ ¬ R.Adj x y
  change (B H).card = (B G).card + _
  have hxy := (ha x).ne
  by_cases hx : s x = s (f x)
  · have h : B H = insert (f x) (B G) := by
      ext y
      by_cases e : y = f x
      · subst y
        simp [B, edge, hx, hxy]
      · simp [B, edge, e]
    have hnot : f x ∉ B G := by simp [B, ha x]
    rw [h, card_insert_of_notMem hnot, if_pos hx]
  · have h : B H = B G := by
      ext y
      by_cases e : y = f x
      · subst y
        simp [B, Ne.symm hx]
      · simp [B, edge, e]
    rw [h, if_neg hx, add_zero]

lemma cut_score (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (reg : H.IsRegularOfDegree (r - 1)) (s : Fin n → Bool)
    (hs : ∀ a, (univ.filter fun x ↦ s x = a).card = r) :
    (∑ x, ((H.neighborFinset x).filter fun y ↦ s y ≠ s x).card) =
      ∑ x, (univ.filter fun y ↦ s y = s x ∧ x ≠ y ∧ ¬ H.Adj x y).card := by
  refine sum_congr rfl fun x _ ↦ ?_
  let S := univ.filter fun y ↦ s y = s x
  let N := H.neighborFinset x
  have hsx : x ∈ S := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have cn : N.card = r - 1 := (card_neighborFinset_eq_degree _ _).trans (reg x)
  have cs : (S.erase x).card = r - 1 := by rw [card_erase_of_mem hsx, show S.card = r from hs _]
  have he : N.filter (fun y ↦ s y ≠ s x) = N \ S.erase x := by
    ext y
    by_cases e : y = x
    · subst y
      simp [N]
    · simp [S, e]
  have he' : (univ.filter fun y ↦ s y = s x ∧ x ≠ y ∧ ¬ H.Adj x y) = S.erase x \ N := by
    ext y
    simp [S, N, ne_comm, and_comm, and_assoc]
  rw [he, he', card_sdiff, card_sdiff, inter_comm, cn, cs]

/-- Start from a deficient partition. Among matchings for which it is
still deficient, take a best one, then switch once more. This bounds
the overshoot, which is essential for the two-cut argument. -/
lemma last_switch (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : n = 2 * r) (s : Fin n → Bool) (f : Fin n → Fin n)
    (hf : Function.Involutive f) (ha : ∀ x, G.Adj x (f x)) :
    let c (g : Fin n → Fin n) :=
      (∑ x, (univ.filter fun y ↦ s y = s x ∧ x ≠ y ∧ ¬ G.Adj x y).card) +
      (univ.filter fun x ↦ s x = s (g x)).card
    c f < 2 * (r - 2) →
    ∃ g : Fin n → Fin n, Function.Involutive g ∧ (∀ x, G.Adj x (g x)) ∧
      2 * (r - 2) ≤ c g ∧ c g < 2 * (r - 2) + 4 := by
  classical
  intro c bad
  let W := univ.filter fun g : Fin n → Fin n ↦
    Function.Involutive g ∧ (∀ x, G.Adj x (g x)) ∧ c g < 2 * (r - 2)
  have hW : f ∈ W := mem_filter.mpr ⟨mem_univ _, hf, ha, bad⟩
  obtain ⟨u, hu, best⟩ := exists_max_image W c ⟨f, hW⟩
  obtain ⟨hu1, hu2, hu3⟩ := (mem_filter.mp hu).2
  have hs : (univ.filter fun x ↦ s x = s (u x)).card +
      (univ.filter fun x ↦ s x ≠ s (u x)).card = 2 * r := by
    exact (card_filter_add_card_filter_not (s := univ) (fun x ↦ s x = s (u x))).trans
      (by rw [card_univ, Fintype.card_fin, hn])
  have hb : (∑ x, (univ.filter fun y ↦ s y = s x ∧ x ≠ y ∧ ¬ G.Adj x y).card) + 4 <
      (univ.filter fun x ↦ s x ≠ s (u x)).card := by
    unfold c at hu3
    omega
  obtain ⟨x, y, hx, hy, he, hxy, hff⟩ := partners G u hu1 s hb
  obtain ⟨g, hg, hga, hgain⟩ := exchange G u hu1 hu2 s hx hy he hxy hff
  have hstep : c g = c u + 4 := by
    unfold c
    rw [hgain, Nat.add_assoc]
  refine ⟨g, hg, hga, ?_, by omega⟩
  by_contra! small
  have := best g (mem_filter.mpr ⟨mem_univ _, hg, hga, small⟩)
  omega

/-- At degree r - 1 the loss on other balanced cuts is harmless.
A genuinely different cut has a complementary lower bound. -/
lemma all_cuts (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hr : 2 ≤ r)
    (reg : H.IsRegularOfDegree (r - 1)) (s : Fin n → Bool)
    (hs : ∀ a, (univ.filter fun x ↦ s x = a).card = r) :
    let c (u : Fin n → Bool) :=
      ∑ x, (univ.filter fun y ↦ u y = u x ∧ x ≠ y ∧ ¬ H.Adj x y).card
    2 * (r - 2) ≤ c s → c s < 2 * (r - 2) + 4 →
    ∀ t : Fin n → Bool, (∀ a, (univ.filter fun x ↦ t x = a).card = r) →
      2 * (r - 2) ≤ c t := by
  intro c hlo hhi t ht
  by_cases mix : ∃ x y, s x = s y ∧ t x ≠ t y
  · have hp : 4 * (r - 1) ≤ c s + c t := two_cuts H (by omega) reg s t hs ht mix
    omega
  push Not at mix
  have heq (x : Fin n) :
      univ.filter (fun y ↦ s y = s x) = univ.filter (fun y ↦ t y = t x) := by
    apply eq_of_subset_of_card_le
    · exact fun y hy ↦ mem_filter.mpr ⟨mem_univ _, mix y x (mem_filter.mp hy).2⟩
    · rw [ht _, hs _]
  have he : c s = c t := by
    refine sum_congr rfl fun x _ ↦ congrArg Finset.card ?_
    ext y
    have hiff : s y = s x ↔ t y = t x := by
      simpa using (show y ∈ univ.filter (fun z ↦ s z = s x) ↔
          y ∈ univ.filter (fun z ↦ t z = t x) by rw [heq])
    simp only [mem_filter, hiff]
  exact he ▸ hlo

/-- Every r-regular graph on 2r vertices has a matching deletion with
simultaneous lower bounds on the balanced cuts, and the deleted matching
can be put back with one extra color. -/
lemma residual (perfect : H2) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : n = 2 * r) (hr : 2 ≤ r) (reg : G.IsRegularOfDegree r) :
    ∃ H : SimpleGraph (Fin n), ∃ _ : DecidableRel H.Adj,
      H.IsRegularOfDegree (r - 1) ∧
      (∃ u : Fin n → Fin n, Function.Involutive u ∧ (∀ x, G.Adj x (u x)) ∧
        ∀ x y, H.Adj x y ↔ G.Adj x y ∧ y ≠ u x) ∧
      (∀ s : Fin n → Bool, (∀ b, (univ.filter fun x ↦ s x = b).card = r) →
        2 * (r - 2) ≤ ∑ x, ((H.neighborFinset x).filter fun y ↦ s y ≠ s x).card) ∧
      (H.lineGraph.Colorable (r - 1) → G.lineGraph.Colorable r) := by
  obtain ⟨f, hf, ha⟩ := perfect n r G hn fun x ↦ (reg x).ge
  obtain ⟨R, dR, hreg, hedge⟩ := deletion G reg f hf ha
  by_cases ok : ∀ s : Fin n → Bool, (∀ b, (univ.filter fun x ↦ s x = b).card = r) →
      2 * (r - 2) ≤ ∑ x, ((R.neighborFinset x).filter fun y ↦ s y ≠ s x).card
  · refine ⟨R, inferInstance, hreg, ⟨f, hf, ha, hedge⟩, ok, fun h ↦ ?_⟩
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using restore G R f hedge h
  push Not at ok
  obtain ⟨s, hs, hbad⟩ := ok
  rw [cut_score R hreg s hs, score G R f ha hedge s] at hbad
  obtain ⟨g, hg, hga, hlo, hhi⟩ := last_switch G hn s f hf ha hbad
  obtain ⟨H, dH, hreg', hedge'⟩ := deletion G reg g hg hga
  refine ⟨H, inferInstance, hreg', ⟨g, hg, hga, hedge'⟩, ?_, fun h ↦ ?_⟩
  · intro t ht
    rw [cut_score H hreg' t ht]
    apply all_cuts H hr hreg' s hs _ _ t ht
    · dsimp only
      rw [score G H g hga hedge' s]
      exact hlo
    · dsimp only
      rw [score G H g hga hedge' s]
      exact hhi
  · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using restore G H g hedge' h

theorem main : H1 → H2 → OMA.R_arxiv_1810_06660_R2.H1 := by
  intro solve perfect n k G _ reg low high even
  obtain ⟨r, he⟩ := even
  have hn : n = 2 * r := by omega
  induction k generalizing G with
  | zero => omega
  | succ k ih =>
    by_cases hk : k + 1 = r
    · subst r
      obtain ⟨H, dH, hreg, _, hcut, extend⟩ := residual perfect G hn (by omega) reg
      exact extend (solve n (k + 1) H low hn hreg hcut)
    · obtain ⟨f, hf, ha⟩ := perfect n r G hn fun x ↦ by rw [reg x]; omega
      obtain ⟨H, dH, hreg, hedge⟩ := deletion G reg f hf ha
      exact restore G H f hedge (ih H hreg (by omega))

end OMA.R_arxiv_1810_06660_R2_H1_R2

