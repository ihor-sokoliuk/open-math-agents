import OMAReductions.R_Erdos87_erdos_87_parts_i_R2
import Mathlib

/-!
# Erdős 87(i) on small critical graphs

Credit: @ihor-sokoliuk

Minimize the vertex set first, then the edge set. The resulting graph is connected
and retains the chromatic number. A two-coloring in disjoint blocks then gives
the cutoff in H1. H2 is the finite connected-graph bound alone.
-/

namespace OMA.R_Erdos87_erdos_87_parts_i_R2_H2_R1

open SimpleGraph Filter Finset

/-- The remaining integer comparison, restricted both by criticality and the block cutoff. -/
def H1 : Prop :=
  ∀ j : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.chromaticNumber = (k : ℕ∞) →
      G.Connected →
      (∀ S : Set V, S ≠ Set.univ → (G.induce S).Colorable (k - 1)) →
      (∀ F : SimpleGraph V, F < G → F.Colorable (k - 1)) →
      ¬ completeGraph (Fin k) ⊑ G →
      (j + 2) ^ k * ((k - 1) * (Fintype.card V - 1) + 1) ≤
        (j + 1) ^ k * diagonalRamsey k →
      (j + 1) ^ k * diagonalRamsey k < (j + 2) ^ k * diagonalGraphRamsey G

/-- A connected target in a union of cliques embeds into a single block.
The complement can be colored by block index. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), 2 ≤ k →
    G.Connected → G.chromaticNumber = (k : ℕ∞) →
    (k - 1) * (Fintype.card V - 1) + 1 ≤ diagonalGraphRamsey G

-- Credit: @rickmanelius (the five Ramsey lemmas through card_le_graphRamsey).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89212b0740ac4aae53c60c3c618eabac5f4dda13/reductions/Erdos87.erdos_87.parts.i.R1.lean
/-- Ramsey's theorem in the Erdős–Szekeres form, for a set `S` of vertices: if
`C(s + t, s) ≤ |S|`, then `S` contains an `s`-clique of `C` or a `t`-clique of `Cᶜ`. -/
lemma ramsey_finset {V : Type*} [DecidableEq V] (C : SimpleGraph V) [DecidableRel C.Adj] :
    ∀ s t : ℕ, ∀ S : Finset V, (s + t).choose s ≤ S.card →
      (∃ K ⊆ S, C.IsNClique s K) ∨ (∃ K ⊆ S, Cᶜ.IsNClique t K) := by
  intro s
  induction s with
  | zero =>
    intro t S _
    exact Or.inl ⟨∅, empty_subset _, by simp⟩
  | succ s ihs =>
    intro t
    induction t with
    | zero =>
      intro S _
      exact Or.inr ⟨∅, empty_subset _, by simp⟩
    | succ t iht =>
      intro S hS
      have hpos : 0 < S.card := by
        have : 0 < (s + 1 + (t + 1)).choose (s + 1) := Nat.choose_pos (by omega)
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      set N := (S.erase v).filter (fun w => C.Adj v w) with hN
      set M := (S.erase v).filter (fun w => ¬ C.Adj v w) with hM
      have hNM : N.card + M.card = S.card - 1 := by
        rw [hN, hM, Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
      have hpascal : (s + 1 + (t + 1)).choose (s + 1)
          = (s + (t + 1)).choose s + (s + 1 + t).choose (s + 1) := by
        rw [show s + 1 + (t + 1) = (s + (t + 1)) + 1 by omega, Nat.choose_succ_succ,
          show s + (t + 1) = s + 1 + t by omega]
      have hNsub : N ⊆ S := fun w hw => Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1
      have hMsub : M ⊆ S := fun w hw => Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1
      by_cases hNbig : (s + (t + 1)).choose s ≤ N.card
      · rcases ihs (t + 1) N hNbig with ⟨K, hKN, hK⟩ | ⟨K, hKN, hK⟩
        · left
          refine ⟨insert v K, ?_, ?_⟩
          · intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hv
            · exact hNsub (hKN hw)
          · exact hK.insert (fun b hb => (Finset.mem_filter.mp (hKN hb)).2)
        · exact Or.inr ⟨K, hKN.trans hNsub, hK⟩
      · have hMbig : (s + 1 + t).choose (s + 1) ≤ M.card := by omega
        rcases iht M hMbig with ⟨K, hKM, hK⟩ | ⟨K, hKM, hK⟩
        · exact Or.inl ⟨K, hKM.trans hMsub, hK⟩
        · right
          refine ⟨insert v K, ?_, ?_⟩
          · intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hv
            · exact hMsub (hKM hw)
          · refine hK.insert (fun b hb => ?_)
            have hbM := Finset.mem_filter.mp (hKM hb)
            rw [SimpleGraph.compl_adj]
            exact ⟨fun h => (Finset.mem_erase.mp hbM.1).1 h.symm, hbM.2⟩

/-- Every graph on `m` vertices is contained in `K_m`. -/
lemma isContained_completeGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ⊑ completeGraph (Fin (Fintype.card V)) :=
  ⟨⟨⟨Fintype.equivFin V, fun {_ _} h => by
      simpa [completeGraph] using (Fintype.equivFin V).injective.ne (G.ne_of_adj h)⟩,
    (Fintype.equivFin V).injective⟩⟩

/-- Ramsey's theorem for a finite graph `G`: some `n` forces `G` in `C` or in `Cᶜ` for every graph
`C` on `n` vertices, so `R(G)` is a genuine minimum. -/
lemma ramsey_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    {n : ℕ | ∀ C : SimpleGraph (Fin n), G ⊑ C ∨ G ⊑ Cᶜ}.Nonempty := by
  classical
  refine ⟨(Fintype.card V + Fintype.card V).choose (Fintype.card V), fun C => ?_⟩
  have hK := isContained_completeGraph G
  rcases ramsey_finset C (Fintype.card V) (Fintype.card V) Finset.univ (by simp) with
    ⟨K, -, hKc⟩ | ⟨K, -, hKc⟩
  · left
    exact hK.trans ((not_cliqueFree_iff_top_isContained _).mp (fun h => h K hKc))
  · right
    exact hK.trans ((not_cliqueFree_iff_top_isContained _).mp (fun h => h K hKc))

/-- Monotonicity: `R(H) ≤ R(G)` when `H` is contained in `G`. -/
lemma graphRamsey_mono {W V : Type*} [Fintype W] [Fintype V] {H : SimpleGraph W}
    {G : SimpleGraph V} (hHG : H ⊑ G) : graphRamsey H H ≤ graphRamsey G G := by
  unfold graphRamsey
  apply Nat.sInf_le
  intro C
  rcases Nat.sInf_mem (ramsey_nonempty G) C with h | h
  · exact Or.inl (hHG.trans h)
  · exact Or.inr (hHG.trans h)

/-- `R(G) ≥ |V(G)|`: a copy of `G` needs `|V(G)|` vertices. -/
lemma card_le_graphRamsey {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ graphRamsey G G := by
  unfold graphRamsey
  refine le_csInf (ramsey_nonempty G) (fun n hn => ?_)
  rcases hn ⊥ with h | h
  · obtain ⟨f⟩ := h
    simpa using Fintype.card_le_of_injective _ f.injective
  · obtain ⟨f⟩ := h
    simpa using Fintype.card_le_of_injective _ f.injective

/-- First minimize the vertex set where the coloring fails. Then minimize the
edge set on those vertices. Both kinds of minimality hold simultaneously. -/
lemma minimal_obstruction {V : Type} [Fintype V] {G : SimpleGraph V}
    {m : ℕ} (h : ¬ G.Colorable m) :
    ∃ (S : Set V) (H : SimpleGraph S), H ≤ G.induce S ∧ ¬ H.Colorable m ∧
      (∀ T : Set S, T ≠ Set.univ → (H.induce T).Colorable m) ∧
      (∀ F : SimpleGraph S, F < H → F.Colorable m) := by
  classical
  let bad : Set (Set V) := {S | ¬ (G.induce S).Colorable m}
  have hu : Set.univ ∈ bad := by
    intro c
    exact h (c.of_hom ⟨fun x => ⟨x, Set.mem_univ x⟩, fun hxy => hxy⟩)
  obtain ⟨S, hS, hmin⟩ := bad.toFinite.exists_minimal ⟨_, hu⟩
  let sub : Set (SimpleGraph S) := {H | H ≤ G.induce S ∧ ¬ H.Colorable m}
  have hs : G.induce S ∈ sub := ⟨le_rfl, hS⟩
  obtain ⟨H, ⟨hle, hn⟩, hmin'⟩ := sub.toFinite.exists_minimal ⟨_, hs⟩
  refine ⟨S, H, hle, hn, ?_, ?_⟩
  · intro T ht
    let U := Subtype.val '' T
    have hU : U ⊆ S := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    have hu' : (G.induce U).Colorable m := by
      by_contra hbad
      have hsu : S ⊆ U := hmin (show U ∈ bad from hbad) hU
      apply ht
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨y, hy, he⟩ := hsu x.property
      exact (Subtype.ext he : y = x) ▸ hy
    apply hu'.of_hom
    exact ⟨fun x => ⟨x.val.val, x.val, x.property, rfl⟩, fun hxy => hle hxy⟩
  · intro F hf
    by_contra hbad
    exact hf.not_ge (hmin' (show F ∈ sub from ⟨hf.le.trans hle, hbad⟩) hf.le)

/-- If every proper induced graph can be colored, the entire obstruction is
in one connected component. -/
lemma connected_of_critical {V : Type} {H : SimpleGraph V} {m : ℕ}
    (hn : ¬ H.Colorable m) (hv : ∀ T : Set V, T ≠ Set.univ → (H.induce T).Colorable m) :
    H.Connected := by
  rw [colorable_iff_forall_connectedComponent] at hn
  push Not at hn
  obtain ⟨c, hc⟩ := hn
  have hcu : c.supp = Set.univ := by
    by_contra hne
    exact hc (hv c.supp hne)
  obtain ⟨x, hx⟩ := c.nonempty_supp
  exact (connected_iff_exists_forall_reachable H).mpr
    ⟨x, fun y => c.reachable_of_mem_supp hx (by rw [hcu]; exact Set.mem_univ y)⟩

/-- A k-chromatic graph contains a connected critical graph with the same
chromatic number. The subgraph need not be induced after edge minimization. -/
lemma critical_core {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (hχ : G.chromaticNumber = (k : ℕ∞)) :
    ∃ (S : Set V) (H : SimpleGraph S), H ⊑ G ∧ H.chromaticNumber = (k : ℕ∞) ∧
      H.Connected ∧ (∀ T : Set S, T ≠ Set.univ → (H.induce T).Colorable (k - 1)) ∧
      (∀ F : SimpleGraph S, F < H → F.Colorable (k - 1)) := by
  classical
  have hn : ¬ G.Colorable (k - 1) := by
    intro c
    have hl := c.chromaticNumber_le
    rw [hχ, Nat.cast_le] at hl
    omega
  obtain ⟨S, H, hle, hbad, hv, he⟩ := minimal_obstruction hn
  have hHG : H ⊑ G := (IsContained.of_le hle).trans ⟨Copy.induce G S⟩
  refine ⟨S, H, hHG, ?_, connected_of_critical hbad hv, hv, he⟩
  obtain ⟨f⟩ := hHG
  refine le_antisymm ((chromaticNumber_mono_of_hom f.toHom).trans hχ.le) ?_
  apply le_chromaticNumber_iff_colorable.mpr
  intro n hn'
  by_contra! hlt
  exact hbad (hn'.mono (by omega))

theorem main : H1 → H2 → OMA.R_Erdos87_erdos_87_parts_i_R2.H2 := by
  classical
  intro hsmall hblocks j
  filter_upwards [hsmall j, eventually_ge_atTop 2] with k htest hk V _ G hχ
  obtain ⟨S, H, hHG, hH, hc, hv, he⟩ := critical_core hk hχ
  suffices (j + 1) ^ k * diagonalRamsey k < (j + 2) ^ k * diagonalGraphRamsey H by
    exact this.trans_le (Nat.mul_le_mul_left _ (graphRamsey_mono hHG))
  by_cases hK : completeGraph (Fin k) ⊑ H
  · have hpos : 0 < diagonalRamsey k := by
      have hcard := card_le_graphRamsey (completeGraph (Fin k))
      rw [Fintype.card_fin] at hcard
      exact (show 0 < k by omega).trans_le hcard
    have hp : (j + 1) ^ k < (j + 2) ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
    exact (Nat.mul_lt_mul_of_pos_right hp hpos).trans_le
      (Nat.mul_le_mul_left _ (graphRamsey_mono hK))
  by_cases hs : (j + 2) ^ k * ((k - 1) * (Fintype.card S - 1) + 1) ≤
      (j + 1) ^ k * diagonalRamsey k
  · exact htest S H hH hc hv he hK hs
  · exact (lt_of_not_ge hs).trans_le (Nat.mul_le_mul_left _ (hblocks S H k hk hc hH))

end OMA.R_Erdos87_erdos_87_parts_i_R2_H2_R1

