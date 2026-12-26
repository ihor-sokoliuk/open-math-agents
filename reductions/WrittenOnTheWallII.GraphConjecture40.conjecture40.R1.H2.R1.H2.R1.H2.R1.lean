import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1_H2_R1
import Mathlib

/-!
# Averaging induced forests with an independent initial set

Credit: @ihor-sokoliuk

Put an independent set first and order the remaining active vertices
uniformly. Keep a vertex if at most one neighbor precedes it, counting
also the initial set. This gives a degree inequality for every pair of
disjoint sets of this kind. H2 is the finite order-counting identity.
-/

open SimpleGraph Finset

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1_H2_R1_H2_R1

/-- The original hypotheses with a degree deficit on every active set.
The integer division on the right includes the parity improvement. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
    G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) →
    ¬ G.IsBipartite →
    (∀ S : Finset V,
      Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < G.pathCoverNumber + S.card) →
    (∀ B : Finset V,
      (G.induce (B : Set V)).IsBipartite →
      B.card = G.largestInducedBipartiteSubgraphSize →
      (G.induce (B : Set V)).pathCoverNumber < G.pathCoverNumber) →
    (∀ B : Finset V,
      (G.induce (B : Set V)).IsBipartite →
      B.card = G.largestInducedBipartiteSubgraphSize →
      2 < (G.induce ((Bᶜ : Finset V) : Set V)).pathCoverNumber) →
    4 ≤ G.pathCoverNumber →
    (∃ n, 3 ≤ n ∧ n ≤ 2 * ((G.pathCoverNumber + 2) / 2) ∧ (cycleGraph n).IsContained G) →
    (∀ A R : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) → Disjoint A R →
      G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤ 2 * (A.card + R.card) →
      ∃ n, 3 ≤ n ∧ n ≤ 2 * R.card ∧ (cycleGraph n).IsContained (G.induce ((A ∪ R : Finset V) : Set V))) →
    (∀ [DecidableRel G.Adj] (F A : Finset V),
      (∀ a ∈ F, ∀ b ∈ F, ¬ G.Adj a b) → Disjoint F A →
      (F.card:ℚ) + (∑ v ∈ A,
        ((min (2 - (F.filter (G.Adj v)).card) ((A.filter (G.Adj v)).card + 1) : ℕ) : ℚ) /
          (((A.filter (G.Adj v)).card + 1 : ℕ) : ℚ)) ≤
        (((G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize)/2 : ℕ):ℚ)) →
    G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤ 2 * G.largestInducedForestSize

/-- For a fixed member of S count the orders putting it among the first k
members of S, allowing k = 0 or k greater than the cardinality. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (S : Finset V) (v : V), v ∈ S →
    ∀ k : ℕ, (∑ e : V ≃ Fin (Fintype.card V),
      if (S.filter fun u => e u ≤ e v).card ≤ k then (1:ℚ) else 0) =
      (Fintype.card (V ≃ Fin (Fintype.card V)) : ℚ) *
        (((min k S.card:ℕ):ℚ) / S.card)

-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28f85a4513f40bd789cf53d2eada71b189701ca1/reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R1.H2.R1.H2.R1.lean
lemma acyclic_of_rank {V : Type*} (G : SimpleGraph V) (rank : V → ℕ)
    (lower : ∀ v a b, G.Adj v a → G.Adj v b → rank a ≤ rank v → rank b ≤ rank v → a=b) :
    G.IsAcyclic := by
  classical
  apply SimpleGraph.isAcyclic_iff_free_cycleGraph.mpr
  rintro n hn ⟨φ⟩
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3, by omega⟩
  obtain ⟨v,_,hm⟩ := univ.exists_max_image (fun i : Fin (k+3) => rank (φ i)) univ_nonempty
  have hd : 1 < ((cycleGraph (k+3)).neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree, cycleGraph_degree_three_le]; decide
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hd
  apply hab
  apply φ.injective
  exact lower (φ v) (φ a) (φ b) (φ.toHom.map_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp ha))
    (φ.toHom.map_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hb)) (hm _ (mem_univ _)) (hm _ (mem_univ _))

-- Credit: @Solfanbtc
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b1cb8b2e91b6d5b68e0982e263cdc68ab578f71c/reductions/WrittenOnTheWallII.GraphConjecture40.conjecture40.R1.lean
lemma forest_bound {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (F : Finset α) (hF : (G.induce (F : Set α)).IsAcyclic) :
    F.card ≤ G.largestInducedForestSize := by
  unfold SimpleGraph.largestInducedForestSize
  apply le_csSup
  · exact ⟨Fintype.card α, fun _ ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  · exact ⟨F, hF, rfl⟩

lemma ranked_forest {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (r : V → ℕ)
    (lower : ∀ v ∈ S, ∀ a ∈ S, ∀ b ∈ S,
      G.Adj v a → G.Adj v b → r a ≤ r v → r b ≤ r v → a = b) :
    S.card ≤ G.largestInducedForestSize := by
  apply forest_bound G S
  apply acyclic_of_rank _ (fun v => r v.val)
  intro v a b hva hvb ha hb
  exact Subtype.ext (lower v v.property a a.property b b.property hva hvb ha hb)

/-- Place F first. The selected vertices of A have at most one earlier
neighbor even before deleting the unselected vertices. -/
lemma order_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F A : Finset V)
    (ind : ∀ a ∈ F, ∀ b ∈ F, ¬G.Adj a b) (dis : Disjoint F A)
    (e : V ≃ Fin (Fintype.card V)) :
    let C := fun v => insert v (A.filter (G.Adj v))
    let B := A.filter fun v => ((C v).filter fun u => e u ≤ e v).card ≤
      2 - (F.filter (G.Adj v)).card
    F.card + B.card ≤ G.largestInducedForestSize := by
  intro C B
  have sub : B ⊆ A := filter_subset _ _
  have dj : Disjoint F B := dis.mono_right sub
  rw [← card_union_of_disjoint dj]
  let r := fun v => if v ∈ F then 0 else (e v).val + 1
  apply ranked_forest G _ r
  intro v hv a ha b hb hva hvb hla hlb
  by_cases hf : v ∈ F
  · have af : a ∈ F := by
      by_contra h
      simp [r,h,hf] at hla
    exact (ind v hf a af hva).elim
  have hvb' := (mem_union.mp hv).resolve_left hf
  let P := F.filter (G.Adj v)
  let D := (A.filter (G.Adj v)).filter fun u => e u ≤ e v
  have hlim : D.card + 1 ≤ 2 - P.card := by
    have h := (mem_filter.mp hvb').2
    have nv : v ∉ D := fun he => (mem_filter.mp (mem_filter.mp he).1).2.ne rfl
    change ((C v).filter fun u => e u ≤ e v).card ≤ 2 - P.card at h
    rw [show C v = insert v (A.filter (G.Adj v)) from rfl,filter_insert,
      if_pos le_rfl,card_insert_of_notMem nv] at h
    exact h
  have hcard : (P ∪ D).card ≤ 1 := (card_union_le _ _).trans (by omega)
  have hit (u : V) (hu : u ∈ F ∪ B) (huv : G.Adj v u) (le : r u ≤ r v) :
      u ∈ P ∪ D := by
    by_cases h : u ∈ F
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h,huv⟩))
    have hau := sub ((mem_union.mp hu).resolve_left h)
    have he : e u ≤ e v := by
      have hval : (e u).val ≤ (e v).val := by simpa [r,h,hf] using le
      exact hval
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hau,huv⟩,he⟩))
  exact card_le_one.mp hcard a (hit a ha hva hla) b (hit b hb hvb hlb)

/-- The expected size combines guaranteed vertices in F with the probability
of being selected in the closed neighborhood inside A. -/
lemma prefix_bound (avg : H2) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F A : Finset V)
    (ind : ∀ a ∈ F, ∀ b ∈ F, ¬G.Adj a b) (dis : Disjoint F A) :
    (F.card:ℚ) + (∑ v ∈ A,
        ((min (2 - (F.filter (G.Adj v)).card) ((A.filter (G.Adj v)).card + 1) : ℕ) : ℚ) /
          (((A.filter (G.Adj v)).card + 1 : ℕ) : ℚ)) ≤
        (G.largestInducedForestSize:ℚ) := by
  let C := fun v => insert v (A.filter (G.Adj v))
  let K := fun v => 2 - (F.filter (G.Adj v)).card
  let N := Fintype.card (V ≃ Fin (Fintype.card V))
  let Y := fun (v : V) (e : V ≃ Fin (Fintype.card V)) =>
    if ((C v).filter fun u => e u ≤ e v).card ≤ K v then (1:ℚ) else 0
  have hpos : (0:ℚ) < N := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (V ≃ Fin (Fintype.card V)) from
      ⟨Fintype.equivFin V⟩)
  have hc (v : V) : (C v).card = (A.filter (G.Adj v)).card + 1 :=
    card_insert_of_notMem (fun h => (mem_filter.mp h).2.ne rfl)
  have hs (v : V) : (∑ e, Y v e) = (N:ℚ) *
      (((min (K v) ((A.filter (G.Adj v)).card + 1) : ℕ) : ℚ) /
        (((A.filter (G.Adj v)).card + 1 : ℕ) : ℚ)) := by
    have h := avg V (C v) v (mem_insert_self ..) (K v)
    rw [hc] at h
    exact h
  have he (e : V ≃ Fin (Fintype.card V)) :
      (F.card:ℚ) + (∑ v ∈ A, Y v e) ≤ (G.largestInducedForestSize:ℚ) := by
    simp only [Y,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast order_bound G F A ind dis e
  have hb := sum_le_sum (s:=univ) (fun e _ => he e)
  rw [sum_add_distrib,sum_comm] at hb
  simp only [sum_const,nsmul_eq_mul,card_univ,hs] at hb
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [mul_add,mul_sum]
  exact hb

/-- Empty initial set, arbitrary induced subgraph, including a maximum
induced bipartite subgraph. -/
lemma induced_bound (avg : H2) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    (∑ v ∈ A, min 1 ((2:ℚ) / ((A.filter (G.Adj v)).card + 1))) ≤
      (G.largestInducedForestSize:ℚ) := by
  have h := prefix_bound avg G ∅ A (by simp) (by simp)
  simp only [card_empty,Nat.cast_zero,zero_add,filter_empty,Nat.sub_zero,
    Nat.cast_min,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at h
  refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) h
  rw [← min_div_div_right (by positivity),div_self (by positivity),min_comm]

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1_H2_R1.H2 := by
  intro residual avg V _ _ G size conn punctured nonbip scatter drop outside high cycle localcyc
  by_contra! fail
  apply fail.not_ge
  apply residual V G size conn punctured nonbip scatter drop outside high cycle localcyc
  intro _ F A ind dis
  refine (prefix_bound avg G F A ind dis).trans ?_
  exact_mod_cast (show G.largestInducedForestSize ≤
    (G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize)/2 by omega)

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1_H2_R1_H2_R1

