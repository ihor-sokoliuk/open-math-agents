import OMAReductions.R_Erdos810_erdos_810_R1
import Mathlib

/-!
# Rainbow four-cycles and dense partial Latin squares

Credit: @ihor-sokoliuk

The open condition H1 concerns only pairs of equal symbols. They lie in distinct
rows and columns, and at least one of their two cross-positions is blank.
H2 places this array on two disjoint shores. The reverse implication below
uses a maximal proper subarray and a bound on its collision count.
-/

open Filter Finset Erdos810
open scoped Classical

namespace OMA.R_Erdos810_erdos_810_R1_H2_R2

/-- A dense partial Latin square in which equal entries never have both cross-entries. -/
def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop,
    ∃ (S : Finset (Fin (2 ^ k) × Fin (2 ^ k))) (c : Fin (2 ^ k) × Fin (2 ^ k) → Fin (2 ^ k)),
      δ * ((2 ^ k : ℕ) : ℝ) ^ 2 ≤ (S.card : ℝ) ∧
      ∀ x ∈ S, ∀ y ∈ S, c x = c y → x ≠ y →
        x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ ((x.1, y.2) ∉ S ∨ (y.1, x.2) ∉ S)

/-- Realization with exactly one edge per filled position. -/
def H2 : Prop :=
  ∀ (n : ℕ) (S : Finset (Fin n × Fin n)) (c : Fin n × Fin n → Fin n),
    (∀ x ∈ S, ∀ y ∈ S, c x = c y → x ≠ y →
      x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ ((x.1, y.2) ∉ S ∨ (y.1, x.2) ∉ S)) →
    ∃ (G : SimpleGraph (Fin (n + n))) (color : Fin (n + n) → Fin (n + n) → Fin (n + n)),
      G.edgeSet.ncard = S.card ∧ C4RainbowColoring G color

/-- Cauchy in terms of ordered collisions, allowing unused labels. -/
lemma collisions {α β : Type} [DecidableEq β] (S : Finset α) (K : Finset β) (f : α → β)
    (hf : ∀ x ∈ S, f x ∈ K) :
    S.card ^ 2 ≤ K.card * (((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card) := by
  let F := fun b => S.filter (fun x => f x = b)
  let C := (S ×ˢ S).filter (fun p => f p.1 = f p.2)
  have hsum : ∑ b ∈ K, (F b).card = S.card := by
    unfold F
    rw [sum_card_fiberwise_eq_card_filter S K f, filter_true_of_mem hf]
  have hsq : ∑ b ∈ K, (F b).card ^ 2 = C.card := by
    have h (b : β) : (F b).card ^ 2 = (C.filter fun p => f p.1 = b).card := by
      rw [sq, ← card_product]
      congr 1
      ext p
      simp only [F, C, mem_product, mem_filter]
      grind
    simp_rw [h]
    rw [sum_card_fiberwise_eq_card_filter C K (fun p => f p.1)]
    exact congrArg card (filter_true_of_mem fun p hp =>
      hf _ (mem_product.mp (mem_filter.mp hp).1).1)
  have h := sum_mul_sq_le_sq_mul_sq K (fun _ => 1 : β → ℕ) (fun b => (F b).card)
  simpa only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, hsum, hsq] using h

/-- A maximal subarray that is proper along both axes hits every position
through a same-symbol row or column. -/
lemma maximal_proper {n : ℕ} (S : Finset (Fin n × Fin n)) (c : Fin n × Fin n → Fin n) :
    ∃ T ⊆ S,
      (∀ x ∈ T, ∀ y ∈ T, c x = c y → x ≠ y → x.1 ≠ y.1 ∧ x.2 ≠ y.2) ∧
      (∀ x ∈ S, ∃ y ∈ T, c x = c y ∧ (x.1 = y.1 ∨ x.2 = y.2)) := by
  let P (T : Finset (Fin n × Fin n)) :=
    ∀ x ∈ T, ∀ y ∈ T, c x = c y → x ≠ y → x.1 ≠ y.1 ∧ x.2 ≠ y.2
  let A := S.powerset.filter P
  have hA : A.Nonempty := ⟨∅, by simp [A, P]⟩
  obtain ⟨T,hT,hmax⟩ := exists_max_image A card hA
  obtain ⟨hsub,hP⟩ := mem_filter.mp hT
  have hs := mem_powerset.mp hsub
  refine ⟨T, hs, hP, fun x hx => ?_⟩
  by_contra! h
  have hxt : x ∉ T := fun ht => (h x ht rfl).1 rfl
  have hnew : insert x T ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hs), ?_⟩
    intro a ha b hb he hn
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact False.elim (hn rfl)
    · exact h _ hb' he
    · exact ⟨(h _ ha' he.symm).1.symm, (h _ ha' he.symm).2.symm⟩
    · exact hP a ha' b hb' he hn
  simpa [card_insert_of_notMem hxt] using hmax _ hnew

/-- Codes 0, 1, 2 distinguish a single cell, an ordered row pair and
an ordered column pair. The unspecified common coordinate is unique:
another such coordinate would complete a non-rainbow rectangle. -/
lemma short_codes {n : ℕ} (S : Finset (Fin n × Fin n)) (c : Fin n × Fin n → Fin n)
    (hr : ∀ i j k l, i ≠ k → j ≠ l →
      (i,j) ∈ S → (k,j) ∈ S → (k,l) ∈ S → (i,l) ∈ S →
      PairwiseDistinct4 (c (i,j)) (c (k,j)) (c (k,l)) (c (i,l)))
    (C : Finset ((Fin n × Fin n) × (Fin n × Fin n)))
    (hC : ∀ p ∈ C, p.1 ∈ S ∧ p.2 ∈ S ∧ c p.1 = c p.2 ∧
      (p.1.1 = p.2.1 ∨ p.1.2 = p.2.2)) :
    C.card ≤ 3 * n ^ 2 := by
  let code : ((Fin n × Fin n) × (Fin n × Fin n)) → Fin 3 × Fin n × Fin n :=
    fun p => if p.1 = p.2 then (0,p.1)
      else if p.1.1 = p.2.1 then (1,p.1.2,p.2.2) else (2,p.1.1,p.2.1)
  have hi : Set.InjOn code ↑C := by
    rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ hp ⟨⟨a,b⟩,⟨d,e⟩⟩ hq h
    obtain ⟨hij,hkl,hc,hp'⟩ := hC _ hp
    obtain ⟨hab,hde,_,hq'⟩ := hC _ hq
    simp only [code, Prod.mk.injEq] at *
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> try grind
    · have ik : i = k := by grind
      have ad : a = d := by grind
      have jb : j = b := by grind
      have le : l = e := by grind
      subst k d b e
      by_cases hia : i = a
      · grind
      exact False.elim ((hr i j a l hia (by grind) hij hab hde hkl).2.2.1 hc)
    · have jl : j = l := by grind
      have be : b = e := by grind
      have ia : i = a := by grind
      have kd : k = d := by grind
      subst l e a d
      by_cases hjb : j = b
      · grind
      exact False.elim ((hr i j k b (by grind) hjb hij hkl hde hab).1 hc)
  simpa [sq] using (card_image_iff.mpr hi).symm.le.trans (card_le_univ (C.image code))

/-- Simultaneous thinning in both directions, losing only a quadratic factor. -/
lemma thin {n : ℕ} (S : Finset (Fin n × Fin n)) (c : Fin n × Fin n → Fin n)
    (hr : ∀ i j k l, i ≠ k → j ≠ l →
      (i,j) ∈ S → (k,j) ∈ S → (k,l) ∈ S → (i,l) ∈ S →
      PairwiseDistinct4 (c (i,j)) (c (k,j)) (c (k,l)) (c (i,l))) :
    ∃ T ⊆ S, S.card ^ 2 ≤ 6 * n ^ 2 * T.card ∧
      ∀ x ∈ T, ∀ y ∈ T, c x = c y → x ≠ y →
        x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ ((x.1, y.2) ∉ T ∨ (y.1, x.2) ∉ T) := by
  obtain ⟨T,hs,hp,hh⟩ := maximal_proper S c
  refine ⟨T,hs,?_,?_⟩
  · let row := fun x : Fin n × Fin n => (true,x.1,c x)
    let col := fun x : Fin n × Fin n => (false,x.2,c x)
    let K := T.image row ∪ T.image col
    let f := fun x => if row x ∈ T.image row then row x else col x
    have hK : K.card ≤ 2 * T.card := by
      rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have hf : ∀ x ∈ S, f x ∈ K := by
      intro x hx
      unfold f
      split
      · exact mem_union_left _ ‹_›
      · rename_i hn
        obtain ⟨y,hy,he,hyx⟩ := hh _ hx
        rcases hyx with hr' | hc
        · exact (hn (mem_image.mpr ⟨y,hy,by simp [row, hr', he]⟩)).elim
        · exact mem_union_right _ (mem_image.mpr ⟨y,hy,by simp [col, hc, he]⟩)
    refine (collisions S K f hf).trans ?_
    rw [show 6 * n ^ 2 * T.card = 2 * T.card * (3 * n ^ 2) by ring]
    refine Nat.mul_le_mul hK (short_codes S c hr _ ?_)
    intro p h
    obtain ⟨hm,he⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    refine ⟨ha,hb,?_⟩
    unfold f at he
    split_ifs at he <;> simp only [row, col, Prod.mk.injEq] at he <;> grind
  · rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl he hn
    obtain ⟨hi,hj⟩ := hp _ hij _ hkl he hn
    refine ⟨hi,hj,?_⟩
    by_contra! h
    exact (hr i j k l hi hj (hs hij) (hs h.2) (hs hkl) (hs h.1)).2.1 he

/-- The two orientations of every edge give filled cells. The empty diagonal
ensures that all four graph vertices of a filled rectangle are distinct. -/
lemma orient {n : ℕ} (G : SimpleGraph (Fin n)) (color : Fin n → Fin n → Fin n)
    (hc : C4RainbowColoring G color) :
    ∃ S : Finset (Fin n × Fin n), S.card = 2 * G.edgeSet.ncard ∧
      ∀ i j k l, i ≠ k → j ≠ l →
        (i,j) ∈ S → (k,j) ∈ S → (k,l) ∈ S → (i,l) ∈ S →
        PairwiseDistinct4 (color i j) (color k j) (color k l) (color i l) := by
  let S := (univ : Finset G.Dart).image SimpleGraph.Dart.toProd
  refine ⟨S,?_,?_⟩
  · unfold S
    rw [card_image_of_injective _ SimpleGraph.Dart.toProd_injective, card_univ,
      G.dart_card_eq_twice_card_edges, ← Set.ncard_coe_finset G.edgeFinset, G.coe_edgeFinset]
  · have hadj : ∀ i j, (i,j) ∈ S → G.Adj i j := by
      intro i j h
      obtain ⟨d,_,hd⟩ := mem_image.mp h
      change G.Adj (i,j).1 (i,j).2
      rw [← hd]
      exact d.adj
    intro i j k l hik hjl hij hkj hkl hil
    have a := hadj _ _ hij
    have b := hadj _ _ hkj
    have d := hadj _ _ hkl
    have e := hadj _ _ hil
    have h := hc.2 i j k l
      ⟨⟨a.ne, hik, e.ne, b.symm.ne, hjl, d.ne⟩, a, b.symm, d, e.symm⟩
    rwa [hc.1 _ _ b.symm, hc.1 _ _ e.symm] at h

/-- From graph density ε to array density 2ε²/3, with the same dyadic index. -/
lemma necessary : OMA.R_Erdos810_erdos_810_R1.H2 → H1 := by
  rintro ⟨ε,hε,h⟩
  refine ⟨2 * ε ^ 2 / 3, by positivity, ?_⟩
  filter_upwards [h] with k hk
  obtain ⟨G,color,he,hc⟩ := hk
  obtain ⟨S,hS,hr⟩ := orient G color hc
  obtain ⟨T,_,ht,hh⟩ := thin S (fun x => color x.1 x.2) hr
  refine ⟨T,_,?_,hh⟩
  let N : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have ht' : (S.card : ℝ) ^ 2 ≤ 6 * N ^ 2 * (T.card : ℝ) := by
    unfold N; exact_mod_cast ht
  have hs : 2 * (ε * N ^ 2) ≤ (S.card : ℝ) := by
    rw [hS, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  apply le_of_mul_le_mul_left _ (show 0 < 6 * N ^ 2 by positivity)
  change 6 * N ^ 2 * (2 * ε ^ 2 / 3 * N ^ 2) ≤ _
  rw [show 6 * N ^ 2 * (2 * ε ^ 2 / 3 * N ^ 2) = (2 * (ε * N ^ 2)) ^ 2 by ring]
  exact (pow_le_pow_left₀ (by positivity) hs 2).trans ht'

/-- Doubling the side length costs a factor four in density and shifts the index by one. -/
theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R1.H2 := by
  rintro ⟨δ,hδ,h⟩ h2
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  refine ⟨δ / 4, by positivity, eventually_atTop.mpr ⟨K+1, ?_⟩⟩
  rintro (_|k) hk
  · omega
  obtain ⟨S,c,hS,hc⟩ := hK k (by omega)
  obtain ⟨G,col,hg,hr⟩ := h2 _ S c hc
  rw [pow_succ, Nat.mul_two]
  refine ⟨G,col,?_,hr⟩
  rw [hg,Nat.cast_add]
  convert hS using 1
  ring

lemma equivalence (h2 : H2) : OMA.R_Erdos810_erdos_810_R1.H2 ↔ H1 :=
  ⟨necessary, fun h => main h h2⟩

end OMA.R_Erdos810_erdos_810_R1_H2_R2

