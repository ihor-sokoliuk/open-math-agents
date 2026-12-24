import OMAReductions.R_opg_jorgensens_conjecture_R1_H2_R2
import Mathlib

/-!
# Small supports of five-branch complete minors

Credit: @ihor-sokoliuk

An exterior component cannot touch all five branch sets. Its external
neighborhood separates it from a missed branch. At support size seven
the neighborhood is a six-cut consisting of the other four branches.
-/

namespace OMA.R_opg_jorgensens_conjecture_R1_H2_R2_H2_R1

open OMA.S_opg_jorgensens_conjecture SimpleGraph

/-- The nonregular case with small supports excluded and a specified
separator for every component outside a seven-vertex support. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    9 ≤ Fintype.card V → IsKConnected G 6 → ¬ HasK6Minor G →
    (∀ v, 6 ≤ (G.neighborFinset v).card) →
    (∃ v, 7 ≤ (G.neighborFinset v).card) →
    (∀ B : Fin 5 → Set V, (∀ i, (B i).Nonempty) →
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i, (G.induce (B i)).Connected) →
      (∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y) →
      let S := ⋃ i, B i
      7 ≤ S.ncard ∧
      (S.ncard = 7 → ∀ C : Set V, (G.induce C).Connected → Disjoint C S →
        (∀ x ∈ C, ∀ y ∉ S, G.Adj x y → y ∈ C) →
        let N := {y : V | y ∉ C ∧ ∃ x ∈ C, G.Adj x y}
        N.ncard = 6 ∧ ¬ (G.induce {v | v ∉ N}).Connected ∧
        ∃ (i : Fin 5) (z : V), B i = {z} ∧ N = S \ {z} ∧
          (∀ j, j ≠ i → B j ⊆ N) ∧
          (C = Sᶜ → G.neighborSet z = N))) →
    IsApex G

/-- The external neighborhood of a nonempty set with a nonneighbor
outside is a separating set of size at least the connectivity. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), IsKConnected G k →
    ∀ C : Set V, C.Nonempty → (∃ z ∉ C, ∀ x ∈ C, ¬ G.Adj x z) →
    let N := {y : V | y ∉ C ∧ ∃ x ∈ C, G.Adj x y}
    k ≤ N.ncard ∧ ¬ (G.induce {v | v ∉ N}).Connected

variable {V : Type} {G : SimpleGraph V} {S C : Set V} {B : Fin 5 → Set V}

/-- Adjoin the outside set as branch zero, shifting the original indices
by one. This uses only the branch model, without connectivity assumptions
on the ambient graph. -/
lemma adjoin_branch
    (hne : ∀ i, (B i).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hc : ∀ i, (G.induce (B i)).Connected)
    (ha : ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y)
    (hC : (G.induce C).Connected) (hout : Disjoint C (⋃ i, B i))
    (hit : ∀ i, ∃ x ∈ C, ∃ y ∈ B i, G.Adj x y) :
    HasK6Minor G := by
  have dc (i : Fin 5) : Disjoint C (B i) :=
    hout.mono_right (Set.subset_iUnion B i)
  let D : Fin 6 → Set V := Fin.cons C B
  have d0 : D 0 = C := rfl
  have ds (i : Fin 5) : D i.succ = B i := Fin.cons_succ _ _ _
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [d0]
      obtain ⟨x⟩ := hC.nonempty
      exact ⟨x, x.2⟩
    | succ i => rw [ds]; exact hne i
  · intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · rw [d0, ds]; apply dc
    · rw [ds, d0]; exact (dc _).symm
    · rw [ds, ds]
      exact hd _ _ fun e ↦ ne (congrArg Fin.succ e)
  · intro i
    cases i using Fin.cases
    · rw [d0]; exact hC
    · rw [ds]; apply hc
  · intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · rw [d0, ds]; apply hit
    · rename_i i
      rw [ds, d0]
      obtain ⟨x, hx, y, hy, he⟩ := hit i
      exact ⟨y, hy, x, hx, he.symm⟩
    · rw [ds, ds]
      exact ha _ _ fun e ↦ ne (congrArg Fin.succ e)

/-- A maximal connected subset of the exterior containing v is closed
under taking neighbors that are still in the exterior. -/
lemma outside [Fintype V] (G : SimpleGraph V) (S : Set V) (v : V) (hv : v ∉ S) :
    ∃ C : Set V, v ∈ C ∧ (G.induce C).Connected ∧ Disjoint C S ∧
      ∀ x ∈ C, ∀ y ∉ S, G.Adj x y → y ∈ C := by
  classical
  let W := Finset.univ.filter (fun A : Set V ↦
    v ∈ A ∧ (G.induce A).Connected ∧ Disjoint A S)
  have sing : (G.induce ({v} : Set V)).Connected :=
    SimpleGraph.Connected.of_subsingleton
  have hW : ({v} : Set V) ∈ W :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, sing, by simpa using hv⟩
  obtain ⟨C, hc, hmax⟩ := Finset.exists_max_image W Set.ncard ⟨_, hW⟩
  obtain ⟨hvc, hcon, hdis⟩ := (Finset.mem_filter.mp hc).2
  refine ⟨C, hvc, hcon, hdis, ?_⟩
  intro x hx y hy ha
  by_contra miss
  have hpair : (G.induce {x,y}).Connected := SimpleGraph.induce_pair_connected_of_adj ha
  have hc' : (G.induce (C ∪ {x,y})).Connected :=
    SimpleGraph.induce_union_connected hcon.preconnected hpair.preconnected
      ⟨x, hx, Set.mem_insert _ _⟩
  have hd' : Disjoint (C ∪ {x,y}) S := by
    rw [Set.disjoint_union_left]
    refine ⟨hdis, Set.disjoint_left.mpr ?_⟩
    intro z hz hzs
    rcases Set.mem_insert_iff.mp hz with h | h
    · exact Set.disjoint_left.mp hdis hx (h ▸ hzs)
    · exact hy ((Set.mem_singleton_iff.mp h) ▸ hzs)
  have hmem : C ∪ {x,y} ∈ W :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hvc, hc', hd'⟩
  have hlt : C ⊂ C ∪ {x,y} := ⟨Set.subset_union_left,
    fun h ↦ miss (h (Or.inr (by simp)))⟩
  exact (Set.ncard_lt_ncard hlt).not_ge (hmax _ hmem)

variable [Fintype V]

/-- For an arbitrary exterior component the boundary and a full missed
branch fit disjointly inside the support. In particular a component
must reach at least six distinct support vertices. -/
lemma budget (sep : H2) (kcon : IsKConnected G 6) (forbid : ¬ HasK6Minor G)
    (hne : ∀ i, (B i).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hc : ∀ i, (G.induce (B i)).Connected)
    (ha : ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y)
    (hC : (G.induce C).Connected) (hout : Disjoint C (⋃ i, B i))
    (closed : ∀ x ∈ C, ∀ y ∉ ⋃ i, B i, G.Adj x y → y ∈ C) :
    let S := ⋃ i, B i
    let N := {y : V | y ∉ C ∧ ∃ x ∈ C, G.Adj x y}
    N ⊆ S ∧ 6 ≤ N.ncard ∧ ¬ (G.induce {v | v ∉ N}).Connected ∧
      ∃ i, B i ⊆ S \ N ∧ N.ncard + (B i).ncard ≤ S.ncard := by
  intro S N
  have hns : N ⊆ S := by
    rintro y ⟨hy, x, hx, he⟩
    by_contra h
    exact hy (closed x hx y h he)
  have miss : ¬ ∀ i, ∃ x ∈ C, ∃ y ∈ B i, G.Adj x y :=
    fun h ↦ forbid (adjoin_branch hne hd hc ha hC hout h)
  push Not at miss
  obtain ⟨i, hi⟩ := miss
  have hi' : B i ⊆ S \ N := by
    intro y hy
    refine ⟨Set.mem_iUnion.mpr ⟨i, hy⟩, ?_⟩
    rintro ⟨_, x, hx, he⟩
    exact hi x hx y hy he
  obtain ⟨z, hz⟩ := hne i
  obtain ⟨u⟩ := hC.nonempty
  obtain ⟨hsize, hdisc⟩ := sep V G 6 kcon C ⟨u, u.2⟩
    ⟨z, fun e ↦ Set.disjoint_left.mp hout e (hi' hz).1, fun x hx ↦ hi x hx z hz⟩
  refine ⟨hns, hsize, hdisc, i, hi', ?_⟩
  have hbound := Set.ncard_le_ncard hi'
  have heq := Set.ncard_sdiff_add_ncard_of_subset hns
  omega

theorem main : H1 → H2 → OMA.R_opg_jorgensens_conjecture_R1_H2_R2.H2 := by
  intro solve sep V _ G _ h9 h6 hno hmin hhigh
  refine solve V G h9 h6 hno hmin hhigh ?_
  intro B hne hd hc ha S
  constructor
  · by_contra! hsmall
    have hlt : S.ncard < (Set.univ : Set V).ncard := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      omega
    obtain ⟨v, _, hv⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
    obtain ⟨C, _, hC, hout, closed⟩ := outside G S v hv
    obtain ⟨_, hlo, _, i, _, hadd⟩ := budget sep h6 hno hne hd hc ha hC hout closed
    have hp := (hne i).ncard_pos
    dsimp only [S] at hsmall
    omega
  intro h7 C hC hout closed N
  obtain ⟨hns, hlo, hdisc, i, hsub, hadd⟩ := budget sep h6 hno hne hd hc ha hC hout closed
  change N.ncard + (B i).ncard ≤ S.ncard at hadd
  change 6 ≤ N.ncard at hlo
  have hp := (hne i).ncard_pos
  have hcard : N.ncard = 6 := by omega
  have hsingle : (B i).ncard = 1 := by omega
  obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hsingle
  have hzB : z ∈ B i := hz.symm ▸ Set.mem_singleton z
  have hzS : z ∈ S := (hsub hzB).1
  have hzN : z ∉ N := (hsub hzB).2
  have eqN : N = S \ {z} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · intro x hx
      exact ⟨hns hx, fun he ↦ hzN ((Set.mem_singleton_iff.mp he) ▸ hx)⟩
    · have h := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hzS)
      rw [Set.ncard_singleton] at h
      omega
  refine ⟨hcard, hdisc, i, z, hz, eqN, ?_, ?_⟩
  · intro j hji x hx
    rw [eqN]
    refine ⟨Set.mem_iUnion.mpr ⟨j, hx⟩, ?_⟩
    intro he
    apply Set.disjoint_left.mp (hd j i hji) hx
    rw [hz]
    exact he
  · intro hext
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · intro y hy
      have hadj : G.Adj z y := hy
      have hyS : y ∈ S := by
        by_contra out
        have hyC : y ∈ C := by rw [hext]; exact out
        exact hzN ⟨fun zc ↦ Set.disjoint_left.mp hout zc hzS, y, hyC, hadj.symm⟩
      rw [eqN]
      exact ⟨hyS, fun he ↦ hadj.ne (Set.mem_singleton_iff.mp he).symm⟩
    · rw [← G.coe_neighborFinset z, Set.ncard_coe_finset, hcard]
      exact hmin z

end OMA.R_opg_jorgensens_conjecture_R1_H2_R2_H2_R1

