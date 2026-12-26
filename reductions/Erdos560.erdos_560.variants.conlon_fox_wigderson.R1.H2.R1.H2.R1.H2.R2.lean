import OMAReductions.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1

/-!
Credit: @ihor-sokoliuk
The two-sided witness condition comes from the parent reduction in PR #285793.

The hypergraph has one vertex per actual host edge and one member for each
distinct edge set of an embedded biclique. Quot identifies host edges that
must receive the same colour. Isolated host edges remain separate classes.
H1 is the open sign estimate. H2 is a general finite counting identity.

Parent source
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos560.erdos_560.variants.conlon_fox_wigderson.R1.H2.R1.H2.R1.lean
-/

namespace OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1_H2_R2

open SimpleGraph

def H1 : Prop := ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n → ∀ m : ℕ, ∀ F : SimpleGraph (Fin m),
    (∀ e ∈ F.edgeSet, ∃ A B : SimpleGraph (Fin m),
    A.edgeSet ∪ B.edgeSet = F.edgeSet ∧ A.edgeSet ∩ B.edgeSet = {e} ∧
    (completeBipartiteGraph (Fin n) (Fin n)).IsContained A ∧ (completeBipartiteGraph (Fin n) (Fin n)).IsContained B ∧
    ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained (A \ B) ∧ ¬ (completeBipartiteGraph (Fin n) (Fin n)).IsContained (B \ A)) → C * F.edgeSet.ncard < n ^ 3 * 2 ^ n →
    ∀ H : Finset (Set F.edgeSet),
      (∀ B, B ∈ H ↔ ∃ f : (Fin n ⊕ Fin n) ↪ Fin m,
        let G := (completeBipartiteGraph (Fin n) (Fin n)).map f
        G ≤ F ∧ B = {e : F.edgeSet | e.val ∈ G.edgeSet}) →
      0 < ∑ S ∈ H.powerset, (-1 : ℤ) ^ S.card *
        2 ^ Nat.card (Quot (fun x y : F.edgeSet => ∃ B ∈ S, x ∈ B ∧ y ∈ B))

def H2 : Prop := ∀ (X Y : Type) [Finite X] [Finite Y] (H : Finset (Set X)),
  (Nat.card {c : X → Y // ∀ B ∈ H, ¬ (∀ x ∈ B, ∀ y ∈ B, c x = c y)} : ℤ) =
    ∑ S ∈ H.powerset, (-1 : ℤ) ^ S.card *
      (Nat.card Y : ℤ) ^ Nat.card (Quot (fun x y : X => ∃ B ∈ S, x ∈ B ∧ y ∈ B))

lemma contained_iff_map {U V : Type} (K : SimpleGraph U) (G : SimpleGraph V) :
    K.IsContained G ↔ ∃ f : U ↪ V, K.map f ≤ G := by
  simp only [isContained_iff_exists_le_comap, map_le_iff_le_comap]

/-- A copy uses either only red edges or only blue edges exactly when
its trace on the host edge set is constant in the colouring. -/
lemma avoids_iff {U V : Type} (K : SimpleGraph U) (F : SimpleGraph V)
    (H : Finset (Set F.edgeSet))
    (hH : ∀ B, B ∈ H ↔ ∃ f : U ↪ V, K.map f ≤ F ∧
      B = {e : F.edgeSet | e.val ∈ (K.map f).edgeSet})
    (R : SimpleGraph V) (hR : R ≤ F) (c : F.edgeSet → Bool)
    (hc : ∀ e : F.edgeSet, c e = true ↔ e.val ∈ R.edgeSet) :
    (¬ K.IsContained R ∧ ¬ K.IsContained (F \ R)) ↔
      ∀ B ∈ H, ¬ (∀ x ∈ B, ∀ y ∈ B, c x = c y) := by
  constructor
  · rintro ⟨hr, hb⟩ B hB hmono
    obtain ⟨f, hf, rfl⟩ := (hH B).mp hB
    by_cases h : ∃ e : F.edgeSet, e.val ∈ (K.map f).edgeSet ∧ c e = true
    · obtain ⟨e, he, hred⟩ := h
      apply hr
      refine (contained_iff_map K R).mpr ⟨f, edgeSet_subset_edgeSet.mp ?_⟩
      intro x hx
      let y : F.edgeSet := ⟨x, edgeSet_mono hf hx⟩
      exact (hc y).mp ((hmono y hx e he).trans hred)
    · apply hb
      refine (contained_iff_map K _).mpr ⟨f, edgeSet_subset_edgeSet.mp ?_⟩
      rw [edgeSet_sdiff]
      intro x hx
      let y : F.edgeSet := ⟨x, edgeSet_mono hf hx⟩
      exact ⟨y.property, fun hr' => h ⟨y, hx, (hc y).mpr hr'⟩⟩
  · intro h
    constructor
    · intro hred
      obtain ⟨f, hf⟩ := (contained_iff_map K R).mp hred
      apply h _ ((hH _).mpr ⟨f, hf.trans hR, rfl⟩)
      intro x hx y hy
      exact ((hc x).mpr (edgeSet_mono hf hx)).trans ((hc y).mpr (edgeSet_mono hf hy)).symm
    · intro hblue
      obtain ⟨f, hf⟩ := (contained_iff_map K _).mp hblue
      apply h _ ((hH _).mpr ⟨f, hf.trans sdiff_le, rfl⟩)
      have hx : ∀ x : F.edgeSet, x.val ∈ (K.map f).edgeSet → c x = false := by
        intro x he
        have hx' := edgeSet_mono hf he
        rw [edgeSet_sdiff] at hx'
        exact Bool.eq_false_iff.mpr (fun ht => hx'.2 ((hc x).mp ht))
      intro x he y hy
      exact (hx x he).trans (hx y hy).symm

lemma from_colouring {V : Type} (F : SimpleGraph V) (c : F.edgeSet → Bool) :
    ∃ R : SimpleGraph V, R ≤ F ∧ ∀ e : F.edgeSet, c e = true ↔ e.val ∈ R.edgeSet := by
  let E : Set (Sym2 V) := {x | ∃ h : x ∈ F.edgeSet, c ⟨x, h⟩ = true}
  refine ⟨fromEdgeSet E, edgeSet_subset_edgeSet.mp ?_, ?_⟩
  · rw [edgeSet_fromEdgeSet]
    rintro x ⟨⟨hx, _⟩, _⟩
    exact hx
  · intro e
    rw [edgeSet_fromEdgeSet]
    exact ⟨fun he => ⟨⟨e.property, he⟩, F.not_isDiag_of_mem_edgeSet e.property⟩,
      fun he => he.1.choose_spec⟩

/-- Counting edge subsets instead of ordered pairs of colour classes. -/
lemma graph_count {U V : Type} [Finite V] (K : SimpleGraph U) (F : SimpleGraph V)
    (H : Finset (Set F.edgeSet))
    (hH : ∀ B, B ∈ H ↔ ∃ f : U ↪ V, K.map f ≤ F ∧
      B = {e : F.edgeSet | e.val ∈ (K.map f).edgeSet}) (h2 : H2) :
    (Nat.card {R : SimpleGraph V // R ≤ F ∧ ¬ K.IsContained R ∧ ¬ K.IsContained (F \ R)} : ℤ) =
      ∑ S ∈ H.powerset, (-1 : ℤ) ^ S.card *
        2 ^ Nat.card (Quot (fun x y : F.edgeSet => ∃ B ∈ S, x ∈ B ∧ y ∈ B)) := by
  classical
  let Rs := {R : SimpleGraph V // R ≤ F ∧ ¬ K.IsContained R ∧ ¬ K.IsContained (F \ R)}
  let Cs := {c : F.edgeSet → Bool // ∀ B ∈ H, ¬ (∀ x ∈ B, ∀ y ∈ B, c x = c y)}
  let colour (R : Rs) (e : F.edgeSet) := decide (e.val ∈ R.val.edgeSet)
  have hc (R : Rs) (e : F.edgeSet) : colour R e = true ↔ e.val ∈ R.val.edgeSet :=
    decide_eq_true_iff
  let g : Rs → Cs := fun R =>
    ⟨colour R, (avoids_iff K F H hH R.val R.property.1 _ (hc R)).mp R.property.2⟩
  have hb : Function.Bijective g := by
    constructor
    · intro R T h
      have hh : colour R = colour T := congrArg Subtype.val h
      apply Subtype.ext
      apply edgeSet_inj.mp
      ext e
      by_cases he : e ∈ F.edgeSet
      · exact (hc R ⟨e, he⟩).symm.trans ((show colour R ⟨e, he⟩ = true ↔
            colour T ⟨e, he⟩ = true by rw [hh]).trans (hc T ⟨e, he⟩))
      · exact iff_of_false (fun h => he (edgeSet_mono R.property.1 h))
          (fun h => he (edgeSet_mono T.property.1 h))
    · intro c
      obtain ⟨R, hr, he⟩ := from_colouring F c.val
      let T : Rs := ⟨R, hr, (avoids_iff K F H hH R hr c.val he).mpr c.property⟩
      refine ⟨T, Subtype.ext ?_⟩
      funext e
      exact Bool.eq_iff_iff.mpr ((hc T e).trans (he e).symm)
  have hcount := h2 F.edgeSet Bool H
  have htwo : Nat.card Bool = 2 := by simp
  rw [htwo, Nat.cast_ofNat] at hcount
  exact (congrArg (Nat.cast : ℕ → ℤ) (Nat.card_eq_of_bijective g hb)).trans hcount

lemma positivity_iff {U V : Type} [Finite V] (K : SimpleGraph U) (F : SimpleGraph V)
    (H : Finset (Set F.edgeSet))
    (hH : ∀ B, B ∈ H ↔ ∃ f : U ↪ V, K.map f ≤ F ∧
      B = {e : F.edgeSet | e.val ∈ (K.map f).edgeSet}) (h2 : H2) :
    (0 < ∑ S ∈ H.powerset, (-1 : ℤ) ^ S.card *
        2 ^ Nat.card (Quot (fun x y : F.edgeSet => ∃ B ∈ S, x ∈ B ∧ y ∈ B))) ↔
      ∃ R : SimpleGraph V, R ≤ F ∧ ¬ K.IsContained R ∧ ¬ K.IsContained (F \ R) := by
  rw [← graph_count K F H hH h2, Nat.cast_pos, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨R⟩, _⟩ => ⟨R.val, R.property⟩, fun ⟨R, hR⟩ => ⟨⟨⟨R, hR⟩⟩, inferInstance⟩⟩

theorem sign_of_parent (h2 : H2) (hp : OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1.H2) : H1 := by
  obtain ⟨C, N, hC, h⟩ := hp
  refine ⟨C, N, hC, ?_⟩
  intro n hn m F hcrit hsize H hH
  exact (positivity_iff (completeBipartiteGraph (Fin n) (Fin n)) F H hH h2).mpr
    (h n hn m F hcrit hsize)

theorem main : H1 → H2 → OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1.H2 := by
  classical
  rintro ⟨C, N, hC, h⟩ h2
  refine ⟨C, N, hC, ?_⟩
  intro n hn m F hcrit hsize
  let K := completeBipartiteGraph (Fin n) (Fin n)
  let T : Set (Set F.edgeSet) := {B | ∃ f : (Fin n ⊕ Fin n) ↪ Fin m, K.map f ≤ F ∧
    B = {e : F.edgeSet | e.val ∈ (K.map f).edgeSet}}
  let H := (Set.toFinite T).toFinset
  have hH : ∀ B, B ∈ H ↔ ∃ f : (Fin n ⊕ Fin n) ↪ Fin m, K.map f ≤ F ∧
      B = {e : F.edgeSet | e.val ∈ (K.map f).edgeSet} := fun B => Set.Finite.mem_toFinset _
  exact (positivity_iff K F H hH h2).mp (h n hn m F hcrit hsize H hH)

end OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1_H2_R2

