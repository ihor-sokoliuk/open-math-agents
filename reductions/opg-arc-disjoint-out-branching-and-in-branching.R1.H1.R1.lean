import OMAReductions.R_opg_arc_disjoint_out_branching_and_in_branching_R1

/-!
# Testing a fixed out-branching on large cuts

The remaining selection problem asks for an out-branching that leaves a
free entering arc on each proper root-containing cut with at least w−1
vertices per layer and at least w vertices immediately before the root.
The fixed-branching characterization is unconditional. The width, degree,
cyclic labeling and arc-connectivity assumptions are those of the parent.
-/
namespace OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1_H1_R1
open OMA.S_opg_arc_disjoint_out_branching_and_in_branching

/-- The remaining global out-branching selection problem. -/
def H1 : Prop := ∃ k : ℕ, ∀ (V : Type) [Fintype V] (D : Digraph V) (w m : ℕ)
    (label : V → ZMod m), k≤w → IsArcStrong D w → 4 ≤ m → w ≤ m → Even m →
    (∀ x y, D.Adj x y → label y=label x+1) →
    (∀ x, let d := {y | D.Adj x y}.ncard; w≤d ∧ d≤w+1) →
    (∀ x, let d := {y | D.Adj y x}.ncard; w≤d ∧ d≤w+1) →
    (∀ x, {y | D.Adj x y}.ncard+{y | D.Adj y x}.ncard≤2*w+1) →
    ∀ u : V, ∃ B : Set (V × V), IsOutBranching D u B ∧
      ∀ U : Set V, u∈U → U ≠ Set.univ → ((∀ i, w-1≤{x | x∈U ∧ label x=i}.ncard) ∧
      w≤{x | x∈U ∧ label x=label u-1}.ncard) → ∃ x ∉ U, ∃ y ∈ U, D.Adj x y ∧ (x,y) ∉ B

/-- A fixed out-branching extends exactly when it passes the large-cut test. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] (D : Digraph V) (w m : ℕ) [NeZero m]
    (label : V → ZMod m), 2≤w → (∀ x y, D.Adj x y → label y=label x+1) →
    (∀ y, w≤{x | D.Adj x y}.ncard) →
    ∀ (u : V) (B : Set (V × V)), IsOutBranching D u B →
    ((∃ C : Set (V × V), IsInBranching D u C ∧ Disjoint B C) ↔
      ∀ U : Set V, u∈U → U ≠ Set.univ → ((∀ i, w-1≤{x | x∈U ∧ label x=i}.ncard) ∧
      w≤{x | x∈U ∧ label x=label u-1}.ncard) → ∃ x ∉ U, ∃ y ∈ U, D.Adj x y ∧ (x,y) ∉ B)

theorem main : H1 → H2 → OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1.H1 := by
  rintro ⟨k,pick⟩ criterion
  refine ⟨max k 2,?_⟩
  rintro V inst D w kw strong ⟨⟨m,label,period,wm,even,step⟩,outDeg,inDeg,sumDeg⟩ u
  have hw : 2≤w := (le_max_right _ _).trans kw
  have : NeZero m := ⟨by omega⟩
  obtain ⟨B,hB,ok⟩ := pick V D w m label ((le_max_left _ _).trans kw) strong
    period wm even step outDeg inDeg sumDeg u
  obtain ⟨C,hC,dis⟩ := (criterion V D w m label hw step (fun y => (inDeg y).1) u B hB).mpr ok
  exact ⟨B,C,hB,hC,dis⟩

end OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1_H1_R1
