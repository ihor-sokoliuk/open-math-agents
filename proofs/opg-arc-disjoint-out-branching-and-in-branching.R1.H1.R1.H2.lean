import OMAReductions.R_opg_arc_disjoint_out_branching_and_in_branching_R1_H1_R1

/-!
# Residual cut characterization of branching extension

A fixed out-branching B extends to a disjoint in-branching precisely when
each large proper root-containing set has an entering arc outside B. If
some vertex cannot reach the root in the residual graph, take the set of
vertices that can. Each non-root target loses only its branching parent
from the in-neighbors; the root loses none. Following the cyclic labels
backward yields at least w−1 vertices in every layer, improved to w
immediately before the root. Equality forces a complete residual incoming
layer and a unique outside parent.

The explicit 2-arc-strong graph on four layers of size two meets all four
bounds simultaneously. Its exhibited out-branching cannot be extended.
The uniform choice of an extendible out-branching remains open.

The in-branching extraction theorem liftIn and the example's connectivity
theorem fiber come from the parent R1. The backward layer induction adapts
its private forward induction allAfter.
-/
namespace OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1_H1_R1

/-- Vertices of a cut on one layer. -/
def layer {V : Type} {m : ℕ} (label : V → ZMod m) (U : Set V) (i : ZMod m) : Set V :=
  {x | x∈U ∧ label x=i}

/-- The layer sizes forced by a cut with no remaining entering arc. -/
def large {V : Type} {m : ℕ} (label : V → ZMod m) (u : V) (w : ℕ) (U : Set V) : Prop :=
  (∀ i, w-1≤(layer label U i).ncard) ∧ w≤(layer label U (label u-1)).ncard

/-- A crossing arc directed into U that is still available. -/
def enters {V : Type} (D : Digraph V) (B : Set (V × V)) (U : Set V) : Prop :=
  ∃ x ∉ U, ∃ y ∈ U, D.Adj x y ∧ (x,y) ∉ B

open OMA.S_opg_arc_disjoint_out_branching_and_in_branching
open OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1 (liftIn)

def residual {V : Type} (D : Digraph V) (B : Set (V × V)) (x y : V) : Prop :=
  D.Adj x y ∧ (x,y) ∉ B

def basin {V : Type} (D : Digraph V) (B : Set (V × V)) (u : V) : Set V :=
  {x | Relation.ReflTransGen (residual D B) x u}

theorem closed_iff {V : Type} {D : Digraph V} {B : Set (V × V)} {U : Set V} :
    ¬enters D B U ↔ ∀ x y, y∈U → residual D B x y → x∈U := by
  constructor
  · intro no x y yU edge
    by_contra miss
    exact no ⟨x,miss,y,yU,edge⟩
  · rintro close ⟨x,nx,y,hy,e⟩
    exact nx (close x y hy e)

theorem basin_closed {V : Type} (D : Digraph V) (B : Set (V × V)) (u : V) :
    ¬enters D B (basin D B u) := by
  apply closed_iff.mpr
  intro x y hy edge
  exact Relation.ReflTransGen.head edge hy

theorem forced_crossing {V : Type} {D : Digraph V} {B C : Set (V × V)} {u : V}
    (hC : IsInBranching D u C) (dis : Disjoint B C) (U : Set V)
    (hu : u∈U) (proper : U≠Set.univ) : enters D B U := by
  by_contra no
  have close := closed_iff.mp no
  apply proper
  apply Set.eq_univ_of_forall
  intro v
  have path := hC.2.2.2 v
  have follow {a b : V} (p : Relation.ReflTransGen (fun x y => (x,y) ∈ C) a b) :
      b∈U → a∈U := by
    induction p with
    | refl => exact id
    | tail prev edge ih =>
      intro yU
      exact ih (close _ _ yU ⟨hC.1 _ edge,fun h => Set.disjoint_left.mp dis h edge⟩)
  exact follow path hu

theorem in_basin_iff {V : Type} {D : Digraph V} {B : Set (V × V)} {u : V} :
    (∃ C : Set (V × V), IsInBranching D u C ∧ Disjoint B C) ↔ basin D B u=Set.univ := by
  constructor
  · rintro ⟨C,hC,dis⟩
    by_contra proper
    exact basin_closed D B u (forced_crossing hC dis _ (Relation.ReflTransGen.refl) proper)
  · intro full
    let A : Set (V × V) := {e | residual D B e.1 e.2}
    have allReach (v : V) : Relation.ReflTransGen (fun x y => (x,y)∈A) v u :=
      show v∈basin D B u from full ▸ Set.mem_univ v
    obtain ⟨C,sub,hC⟩ := liftIn D u A (fun _ h => h.1) allReach
    exact ⟨C,hC,Set.disjoint_left.mpr (fun {_} hb hc => (sub hc).2 hb)⟩

open OMA.S_opg_arc_disjoint_out_branching_and_in_branching

theorem pred_mem {V : Type} {m : ℕ} {label : V → ZMod m} {D : Digraph V}
    (step : ∀ x y,D.Adj x y → label y=label x+1) {x y : V} {U : Set V}
    (inside : x∈U) (edge : D.Adj x y) : x∈layer label U (label y-1) := by
  refine ⟨inside,?_⟩
  rw [step x y edge];abel

theorem root_layer {V : Type} [Fintype V] {D : Digraph V} {m w : ℕ} {label : V → ZMod m}
    {u : V} {B : Set (V × V)} {U : Set V} (hB : IsOutBranching D u B)
    (hu : u∈U) (no : ¬enters D B U) (step : ∀ x y,D.Adj x y → label y=label x+1)
    (din : ∀ y,w≤{x | D.Adj x y}.ncard) : w≤(layer label U (label u-1)).ncard := by
  apply (din u).trans
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro x edge
  exact pred_mem step (closed_iff.mp no x u hu ⟨edge,hB.2.1 x⟩) edge

theorem neighbor_cover {V : Type} {D : Digraph V} {m : ℕ} {label : V → ZMod m}
    {u y : V} {B : Set (V × V)} {U : Set V} (hB : IsOutBranching D u B)
    (yU : y∈U) (ny : y≠u) (no : ¬enters D B U)
    (step : ∀ x y,D.Adj x y → label y=label x+1) :
    ∃ p : V, (p,y)∈B ∧ {x | D.Adj x y}⊆insert p (layer label U (label y-1)) := by
  obtain ⟨p,hp,unique⟩ := hB.2.2.1 y ny
  refine ⟨p,hp,?_⟩
  intro x edge
  by_cases used : (x,y)∈B
  · exact Or.inl (unique x used)
  · exact Or.inr (pred_mem step (closed_iff.mp no x y yU ⟨edge,used⟩) edge)

theorem previous_size {V : Type} [Fintype V] {D : Digraph V} {m w : ℕ} {label : V → ZMod m}
    {u y : V} {B : Set (V × V)} {U : Set V} (hB : IsOutBranching D u B)
    (yU : y∈U) (no : ¬enters D B U) (step : ∀ x y,D.Adj x y → label y=label x+1)
    (din : ∀ y,w≤{x | D.Adj x y}.ncard) : w-1≤(layer label U (label y-1)).ncard := by
  by_cases ny : y=u
  · subst y
    exact (Nat.sub_le _ _).trans (root_layer hB yU no step din)
  · obtain ⟨p,_,cover⟩ := neighbor_cover hB yU ny no step
    have b := (din y).trans ((Set.ncard_le_ncard cover).trans (Set.ncard_insert_le _ _))
    omega

/-- Reverse-label version of the parent's private allAfter induction. -/
theorem all_before {m : ℕ} [NeZero m] {a : ZMod m} {Q : ZMod m → Prop} (start : Q a)
    (prev : ∀ i,Q i → Q (i-1)) : ∀ i,Q i := by
  intro i
  have aux (n : ℕ) : Q (a-(n : ZMod m)) := by
    induction n with
    | zero => simpa using start
    | succ n ih => simpa only [Nat.cast_succ,sub_add_eq_sub_sub] using prev _ ih
  have eqn : (((a-i).val : ℕ) : ZMod m)=a-i := ZMod.natCast_zmod_val _
  convert aux (a-i).val using 1
  rw [eqn];abel

theorem saturated_large {V : Type} [Fintype V] {D : Digraph V} {m w : ℕ} [NeZero m]
    {label : V → ZMod m} {u : V} {B : Set (V × V)} {U : Set V}
    (hB : IsOutBranching D u B) (hw : 2≤w) (hu : u∈U) (no : ¬enters D B U)
    (step : ∀ x y,D.Adj x y → label y=label x+1) (din : ∀ y,w≤{x | D.Adj x y}.ncard) :
    large label u w U := by
  have nonempty (i : ZMod m) : (layer label U i).Nonempty := by
    apply all_before (a := label u) (Q := fun i => (layer label U i).Nonempty)
    · exact ⟨u,hu,rfl⟩
    · rintro j ⟨v,hv,eqn⟩
      have lower := previous_size hB hv no step din
      rw [eqn] at lower
      exact (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  refine ⟨?_,root_layer hB hu no step din⟩
  intro i
  obtain ⟨y,yU,eqn⟩ := nonempty (i+1)
  simpa only [eqn,add_sub_cancel_right] using previous_size hB yU no step din

open OMA.S_opg_arc_disjoint_out_branching_and_in_branching

theorem characterize : H2 := by
  intro V inst D w m nz label hw step din u B hB
  constructor
  · rintro ⟨C,hC,dis⟩ U hu proper _
    exact forced_crossing hC dis U hu proper
  · intro ok
    apply in_basin_iff.mpr
    by_contra proper
    let U := basin D B u
    have root : u∈U := Relation.ReflTransGen.refl
    have no : ¬enters D B U := basin_closed _ _ _
    exact no (ok U root proper (saturated_large hB hw root no step din))

/-- If a preceding layer has the minimum allowed size, every vertex of it
sends a residual arc to the chosen vertex in the next layer. Its sole
branching parent lies outside the cut, and its total indegree equals w. -/
theorem tight_layer {V : Type} [Fintype V] {D : Digraph V} {m w : ℕ}
    {label : V → ZMod m} {u y : V} {B : Set (V × V)} {U : Set V}
    (hB : IsOutBranching D u B) (hw : 2≤w) (hy : y∈U) (no : ¬enters D B U)
    (step : ∀ x y,D.Adj x y → label y=label x+1) (din : ∀ y,w≤{x | D.Adj x y}.ncard)
    (tight : (layer label U (label y-1)).ncard=w-1) :
    y≠u ∧ {x | D.Adj x y}.ncard=w ∧
    (∃! p, p∉U ∧ D.Adj p y) ∧
    (∀ x∈layer label U (label y-1),residual D B x y) := by
  have ny : y≠u := by
    rintro rfl
    have := root_layer hB hy no step din
    omega
  obtain ⟨p,hp,cover⟩ := neighbor_cover hB hy ny no step
  let S := layer label U (label y-1)
  have size : S.ncard=w-1 := tight
  have hn := din y
  have limit : (insert p S).ncard≤w := (Set.ncard_insert_le _ _).trans (by omega)
  have cover' : {x | D.Adj x y} ⊆ insert p S := cover
  have eqn := Set.eq_of_subset_of_ncard_le cover' (limit.trans hn)
  have cardEq : {x | D.Adj x y}.ncard=w := le_antisymm ((Set.ncard_le_ncard cover').trans limit) hn
  have outside : p∉U := by
    intro pU
    have pS : p∈S := pred_mem step pU (hB.1 _ hp)
    have collapse : insert p S=S := Set.insert_eq_of_mem pS
    rw [eqn,collapse,size] at hn
    omega
  obtain ⟨q,hq,unique⟩ := hB.2.2.1 y ny
  have forced {x : V} (inx : (x,y)∈B) : x=p := (unique x inx).trans (unique p hp).symm
  refine ⟨ny,cardEq,⟨p,⟨outside,hB.1 _ hp⟩,?_⟩,?_⟩
  · rintro x ⟨xo,adj⟩
    by_contra ne
    exact xo (closed_iff.mp no x y hy ⟨adj,fun used => ne (forced used)⟩)
  · intro x hx
    have adj : x∈{x | D.Adj x y} := eqn ▸ Set.mem_insert_of_mem _ hx
    exact ⟨adj,fun used => outside (forced used ▸ hx.1)⟩

theorem selection_iff : H1 ↔ OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1.H1 := by
  refine ⟨fun choose => main choose characterize,?_⟩
  rintro ⟨k,solve⟩
  refine ⟨k,?_⟩
  intro V inst D w m label kw strong period wm even step outDeg inDeg sumDeg u
  obtain ⟨B,C,hB,hC,dis⟩ := solve V D w kw strong
    ⟨⟨m,label,period,wm,even,step⟩,outDeg,inDeg,sumDeg⟩ u
  exact ⟨B,hB,fun U hu proper _ => forced_crossing hC dis U hu proper⟩

open OMA.S_opg_arc_disjoint_out_branching_and_in_branching

abbrev QVertex := ZMod 4 × Fin 2

def QGraph : Digraph QVertex := ⟨fun x y => y.1=x.1+1⟩
def QRoot : QVertex := (0,0)
def qParent (x : QVertex) : QVertex :=
  match x.1.val,x.2.val with
  | 0,0 => (0,0)
  | 0,_ => (3,0)
  | 1,0 => (0,0)
  | 1,_ => (0,1)
  | 2,_ => (1,0)
  | _,_ => (2,0)
def qDepth (x : QVertex) : ℕ :=
  match x.1.val,x.2.val with
  | 0,0 => 0
  | 0,_ => 4
  | 1,0 => 1
  | 1,_ => 5
  | 2,_ => 2
  | _,_ => 3
def QTree : Set (QVertex × QVertex) := {e | e.2≠QRoot ∧ e.1=qParent e.2}
def QCut : Finset QVertex := {(0,0),(1,1),(2,1),(3,0),(3,1)}

theorem example_strong : IsArcStrong QGraph 2 := by
  intro T hT x y
  exact OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1.fiber T hT (by omega) x y

theorem example_degrees (v : QVertex) :
    {x | QGraph.Adj v x}.ncard=2 ∧ {x | QGraph.Adj x v}.ncard=2 := by
  have fibers (i : ZMod 4) : {x : QVertex | x.1=i}.ncard=2 := by
    have eqn : {x : QVertex | x.1=i}=({(i,0),(i,1)} : Set QVertex) := by
      ext ⟨a,b⟩
      fin_cases b <;> simp
    rw [eqn]
    exact Set.ncard_pair (by simp)
  refine ⟨fibers (v.1+1),?_⟩
  have eqn : {x | QGraph.Adj x v}={x : QVertex | x.1=v.1-1} := by
    ext x
    change v.1=x.1+1 ↔ x.1=v.1-1
    constructor <;> intro e
    · rw [e];abel
    · rw [e];abel
  rw [eqn]
  exact fibers _

theorem example_out : IsOutBranching QGraph QRoot QTree := by
  have rows : ∀ v : QVertex, v≠QRoot →
      v.1=(qParent v).1+1 ∧ qDepth (qParent v)<qDepth v := by decide
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨x,v⟩ ⟨hn,eqn⟩
    change x=qParent v at eqn
    exact eqn ▸ (rows v hn).1
  · exact fun x h => h.1 rfl
  · intro v hn
    exact ⟨qParent v,⟨hn,rfl⟩,fun _ h => h.2⟩
  · have aux (n : ℕ) : ∀ v : QVertex,qDepth v=n →
        Relation.ReflTransGen (fun x y : QVertex => (x,y)∈QTree) QRoot v := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro v ev
        by_cases hn : v=QRoot
        · exact hn ▸ Relation.ReflTransGen.refl
        · exact .tail (ih _ (ev ▸ (rows v hn).2) _ rfl) ⟨hn,rfl⟩
    exact fun v => aux _ _ rfl

theorem example_closed : ¬enters QGraph QTree (↑QCut : Set QVertex) := by
  have table : ∀ x y : QVertex, y∈QCut → y.1=x.1+1 →
      ¬(y≠QRoot ∧ x=qParent y) → x∈QCut := by decide
  exact closed_iff.mpr fun x y hy edge => table x y hy edge.1 edge.2

theorem example_fails : ¬∃ C : Set (QVertex × QVertex), IsInBranching QGraph QRoot C ∧ Disjoint QTree C := by
  rintro ⟨C,hC,dis⟩
  apply example_closed
  apply forced_crossing hC dis
  · exact (by decide : QRoot∈QCut)
  · intro full
    have h : ((0,1) : QVertex)∈(↑QCut : Set QVertex) := full ▸ Set.mem_univ _
    exact (by decide : ((0,1) : QVertex)∉QCut) h

theorem example_basin : basin QGraph QTree QRoot=(↑QCut : Set QVertex) := by
  apply Set.Subset.antisymm
  · intro x hx
    have mem : ∀ {a b : QVertex}, Relation.ReflTransGen (residual QGraph QTree) a b →
        b∈QCut → a∈QCut := by
      intro a b path
      induction path with
      | refl => exact id
      | tail _ edge ih => exact fun h => ih (closed_iff.mp example_closed _ _ h edge)
    exact mem hx (by decide : QRoot∈QCut)
  · intro x hx
    have edge (a b : QVertex) (adj : b.1=a.1+1) (free : ¬(b≠QRoot ∧ a=qParent b)) :
        residual QGraph QTree a b := ⟨adj,free⟩
    have h30 : (3,0)∈basin QGraph QTree QRoot :=
      Relation.ReflTransGen.single (edge (3,0) QRoot (by decide) (by decide))
    have h31 : (3,1)∈basin QGraph QTree QRoot :=
      Relation.ReflTransGen.single (edge (3,1) QRoot (by decide) (by decide))
    have h21 : (2,1)∈basin QGraph QTree QRoot :=
      Relation.ReflTransGen.head (edge (2,1) (3,0) (by decide) (by decide)) h30
    have h11 : (1,1)∈basin QGraph QTree QRoot :=
      Relation.ReflTransGen.head (edge (1,1) (2,1) (by decide) (by decide)) h21
    change x∈QCut at hx
    simp only [QCut,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact Relation.ReflTransGen.refl
    · exact h11
    · exact h21
    · exact h30
    · exact h31

theorem example_profile (i : ZMod 4) :
    (layer Prod.fst (basin QGraph QTree QRoot) i).ncard=if i=3 then 2 else 1 := by
  rw [example_basin]
  have eqn : layer Prod.fst (↑QCut : Set QVertex) i = ↑(QCut.filter (fun v => v.1=i)) := by
    ext x
    simp [layer]
  rw [eqn,Set.ncard_coe_finset]
  exact (by decide : ∀ j : ZMod 4,(QCut.filter (fun v => v.1=j)).card=if j=3 then 2 else 1) i

end OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1_H1_R1

theorem OMA.solution : OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1_H1_R1.H2 := OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1_H1_R1.characterize
