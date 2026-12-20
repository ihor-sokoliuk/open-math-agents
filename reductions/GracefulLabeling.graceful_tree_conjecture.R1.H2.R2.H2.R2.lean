import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R2
import Mathlib

/-!
# Transferring widths by reflecting selected labels

Credit: @ihor-sokoliuk

An edge with labels u,v can transfer width |u-v| to |m-u-v| when
exactly one endpoint is reflected about m/2. A directed path from the
duplicate width D=m+2-b to the hole b provides a set of edges whose
transfers fill the hole without losing coverage. This alone does not
prevent repeated labels.

For a tree, every set of edges is a cut. The corresponding reflection
is injective precisely when paths between mirror labels meet that cut
evenly. We allow any near labeling with the same b before declaring a
width or parity obstruction.
-/

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R2_H2_R2

open SimpleGraph
open scoped Classical

/-- Any prescribed edge set on a tree is realized by binary colors.
Use the parity of the marked edges on the unique root path. -/
lemma tree_colors {V : Type} (T : SimpleGraph V) (tree : T.IsTree) (S : Set (Sym2 V)) :
    ∃ c : V → ℕ, (∀ x, c x < 2) ∧ ∀ x y, T.Adj x y → (c x ≠ c y ↔ s(x,y) ∈ S) := by
  obtain ⟨r⟩ := tree.connected.nonempty
  choose p hp _ using fun x => tree.existsUnique_path r x
  let c (x : V) := ((p x).edges.filter (fun e => decide (e ∈ S))).length % 2
  have step (x y : V) (h : T.Adj x y) (mem : x ∈ (p y).support) :
      c x ≠ c y ↔ s(x,y) ∈ S := by
    have e := tree.isAcyclic.path_concat (hp x) (hp y) h mem
    unfold c
    rw [e,Walk.edges_concat,List.concat_eq_append,List.filter_append,List.length_append]
    by_cases b : s(x,y) ∈ S
    · simp [b]; omega
    · simp [b]
  refine ⟨c,fun x => Nat.mod_lt _ (by decide),?_⟩
  intro x y h
  by_cases mem : x ∈ (p y).support
  · exact step x y h mem
  · have back := tree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
      (hp x) (hp y) h mem
    rw [ne_comm,Sym2.eq_swap]
    exact step y x h.symm back

/-- The endpoint colors disagree exactly when the walk crosses an odd
number of marked edges. -/
lemma walk_parity {V : Type} {T : SimpleGraph V} (S : Set (Sym2 V)) (c : V → ℕ)
    (small : ∀ x, c x < 2)
    (cut : ∀ x y, T.Adj x y → (c x ≠ c y ↔ s(x,y) ∈ S))
    {x y : V} (p : T.Walk x y) :
    c x ≠ c y ↔ (p.edges.filter (fun e => decide (e ∈ S))).length % 2 = 1 := by
  induction p with
  | nil => simp
  | @cons x z y h p ih =>
    have hx := small x
    have hz := small z
    have hy := small y
    have pair := cut x z h
    by_cases mem : s(x,z) ∈ S
    · simp only [Walk.edges_cons,List.filter_cons,decide_eq_true_eq,if_pos mem,List.length_cons]
      have := pair.mpr mem
      omega
    · simp only [Walk.edges_cons,List.filter_cons,decide_eq_true_eq,if_neg mem]
      have : c x = c z := by by_contra e; exact mem (pair.mp e)
      rw [this,ih]

/-- Conversely, an odd marked path between mirror labels makes the two
reflected values coincide. No choice of the root color can avoid it. -/
lemma collision_of_odd {V : Type} {T : SimpleGraph V} (S : Set (Sym2 V))
    (m : ℕ) (f c : V → ℕ) (small : ∀ x, c x < 2)
    (cut : ∀ x y, T.Adj x y → (c x ≠ c y ↔ s(x,y) ∈ S))
    {x y : V} (mirror : f x + f y = m) (p : T.Walk x y)
    (odd : (p.edges.filter (fun e => decide (e ∈ S))).length % 2 = 1) :
    ¬ Function.Injective (fun v => if c v = 0 then f v else m - f v) := by
  have ne := (walk_parity S c small cut p).mpr odd
  have sx := small x
  have sy := small y
  intro inj
  apply ne
  apply congrArg c
  apply inj
  dsimp only
  split_ifs <;> omega

/-- A direct transfer from the duplicate to the missing width is impossible. -/
lemma width_sum_bound (m u v : ℕ) (hu : u ≤ m) (hv : v ≤ m) :
    Nat.dist u v + Nat.dist m (u+v) ≤ m := by
  unfold Nat.dist
  omega

lemma reflect {V : Type} (m : ℕ) (f c : V → ℕ)
    (inj : Function.Injective f) (bound : ∀ x, f x ≤ m) (small : ∀ x, c x < 2)
    (mirror : ∀ x y, f x + f y = m → c x = c y) :
    let g := fun x => if c x = 0 then f x else m - f x
    Function.Injective g ∧ (∀ x, g x ≤ m) ∧
      ∀ x y, Nat.dist (g x) (g y) =
        if c x = c y then Nat.dist (f x) (f y) else Nat.dist m (f x + f y) := by
  intro g
  refine ⟨?_,?_,?_⟩
  · intro x y eq
    have := mirror x y
    have hx := bound x
    have hy := bound y
    apply inj
    dsimp [g] at eq
    split_ifs at eq <;> omega
  · intro x
    have := bound x
    unfold g
    split <;> omega
  · intro x y
    have sx := small x
    have sy := small y
    have hx := bound x
    have hy := bound y
    dsimp [g,Nat.dist]
    split_ifs <;> omega


/-- Mark edges along a directed width path. At a return to D restart
the marking, reserving one of the two distinct edges of width D. -/
lemma marking {V : Type} (T : SimpleGraph V) (f : V → ℕ) (m D b : ℕ)
    (pair : ∃ x y u v, T.Adj x y ∧ T.Adj u v ∧ s(x,y) ≠ s(u,v) ∧
        Nat.dist (f x) (f y) = D ∧ Nat.dist (f u) (f v) = D)
    (path : Relation.ReflTransGen (fun i j => ∃ x y, T.Adj x y ∧
      Nat.dist (f x) (f y) = i ∧ Nat.dist m (f x + f y) = j) D b)
    (ne : b ≠ D) :
    ∃ S : Set (Sym2 V), (∃ x y, T.Adj x y ∧ s(x,y) ∉ S ∧ Nat.dist (f x) (f y) = D) ∧
      (∃ x y, T.Adj x y ∧ s(x,y) ∈ S ∧ Nat.dist m (f x + f y) = b) ∧
      ∀ x y, T.Adj x y → s(x,y) ∈ S → Nat.dist (f x) (f y) ≠ D →
        ∃ u v, T.Adj u v ∧ s(u,v) ∈ S ∧ Nat.dist m (f u + f v) = Nat.dist (f x) (f y) := by
  induction path with
  | refl => exact (ne rfl).elim
  | @tail a b _ e ih =>
    obtain ⟨x,y,adj,w,alt⟩ := e
    by_cases start : a = D
    · have width : Nat.dist (f x) (f y) = D := w.trans start
      refine ⟨{s(x,y)},?_,⟨x,y,adj,rfl,alt⟩,?_⟩
      · obtain ⟨i,j,u,v,e₁,e₂,diff,w₁,w₂⟩ := pair
        by_cases eq : s(i,j) = s(x,y)
        · exact ⟨u,v,e₂,fun h => diff (eq.trans (Eq.symm h)),w₂⟩
        · exact ⟨i,j,e₁,eq,w₁⟩
      · intro i j _ hij bad
        change s(i,j) = s(x,y) at hij
        rcases Sym2.eq_iff.mp hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact (bad width).elim
        · exact (bad ((Nat.dist_comm _ _).trans width)).elim
    · obtain ⟨S,⟨i,j,ij,unused,wi⟩,⟨u,v,uv,marked,hit⟩,rest⟩ := ih start
      refine ⟨insert s(x,y) S,⟨i,j,ij,?_,wi⟩,
        ⟨x,y,adj,Set.mem_insert _ _,alt⟩,?_⟩
      · intro h
        rcases Set.mem_insert_iff.mp h with eq|mem
        · apply start
          rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact w.symm.trans wi
          · exact w.symm.trans ((Nat.dist_comm _ _).trans wi)
        · exact unused mem
      · intro i' j' adj' sel nd
        rcases Set.mem_insert_iff.mp sel with eq|old
        · refine ⟨u,v,uv,Set.mem_insert_of_mem _ marked,?_⟩
          rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact hit.trans w.symm
          · exact hit.trans (w.symm.trans (Nat.dist_comm _ _))
        · obtain ⟨r,t,adjrt,h,wr⟩ := rest i' j' adj' old nd
          exact ⟨r,t,adjrt,Set.mem_insert_of_mem _ h,wr⟩

/-- A parity-compatible transfer set gives all widths after reflection. -/
lemma repair {V : Type} (T : SimpleGraph V) (tree : T.IsTree)
    (m D b : ℕ) (f : V → ℕ) (inj : Function.Injective f) (bound : ∀ x, f x ≤ m)
    (cover : ∀ d ∈ Finset.Icc 1 m, d ≠ b → ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d)
    (S : Set (Sym2 V)) (valid : (∃ x y, T.Adj x y ∧ s(x,y) ∉ S ∧ Nat.dist (f x) (f y) = D) ∧
      (∃ x y, T.Adj x y ∧ s(x,y) ∈ S ∧ Nat.dist m (f x + f y) = b) ∧
      ∀ x y, T.Adj x y → s(x,y) ∈ S → Nat.dist (f x) (f y) ≠ D →
        ∃ u v, T.Adj u v ∧ s(u,v) ∈ S ∧ Nat.dist m (f u + f v) = Nat.dist (f x) (f y))
    (even : ∀ x y, f x + f y = m → ∀ p : T.Walk x y, p.IsPath →
      (p.edges.filter (fun e => decide (e ∈ S))).length % 2 ≠ 1) :
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ m) ∧
      ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (g x) (g y) = d := by
  obtain ⟨c,small,cut⟩ := tree_colors T tree S
  have mirror (x y) (mirrorSum : f x + f y = m) : c x = c y := by
    obtain ⟨p,hp,_⟩ := tree.existsUnique_path x y
    by_contra ne
    exact even x y mirrorSum p hp ((walk_parity S c small cut p).mp ne)
  let g := fun x => if c x = 0 then f x else m - f x
  obtain ⟨gi,gb,changeWidth⟩ := reflect m f c inj bound small mirror
  obtain ⟨⟨i,j,ij,unused,spare⟩,⟨u,v,uv,marked,hit⟩,rest⟩ := valid
  have keep (x y) (e : T.Adj x y) (no : s(x,y) ∉ S) :
      Nat.dist (g x) (g y) = Nat.dist (f x) (f y) := by
    have eq : c x = c y := by by_contra h; exact no ((cut x y e).mp h)
    exact (changeWidth x y).trans (if_pos eq)
  have move (x y) (e : T.Adj x y) (yes : s(x,y) ∈ S) :
      Nat.dist (g x) (g y) = Nat.dist m (f x + f y) :=
    (changeWidth x y).trans (if_neg ((cut x y e).mpr yes))
  refine ⟨g,gi,gb,?_⟩
  intro d hd
  by_cases hole : d = b
  · exact ⟨u,v,uv,(move u v uv marked).trans (hit.trans hole.symm)⟩
  by_cases dup : d = D
  · exact ⟨i,j,ij,(keep i j ij unused).trans (spare.trans dup.symm)⟩
  obtain ⟨x,y,xy,w⟩ := cover d hd hole
  by_cases sel : s(x,y) ∈ S
  · obtain ⟨a,z,az,sel',new⟩ := rest x y xy sel (w.symm ▸ dup)
    exact ⟨a,z,az,(move a z az sel').trans (new.trans w)⟩
  · exact ⟨x,y,xy,(keep x y xy sel).trans w⟩


/-- No width route. Every near labeling for this hole exhibits a closed
set of widths containing the duplicate but omitting the hole. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → let m := T.edgeFinset.card
    ∀ b ∈ Finset.Icc 1 m, let D := m+2-b
    let near := fun f : V → ℕ => Function.Injective f ∧ (∀ x, f x ≤ m) ∧
      (∀ d ∈ Finset.Icc 1 m, d ≠ b → ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d) ∧
      (¬ ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = b) ∧
      ∃ x y u v, T.Adj x y ∧ T.Adj u v ∧ s(x,y) ≠ s(u,v) ∧
        Nat.dist (f x) (f y) = D ∧ Nat.dist (f u) (f v) = D
    let arc := fun (f : V → ℕ) i j => ∃ x y, T.Adj x y ∧
      Nat.dist (f x) (f y) = i ∧ Nat.dist m (f x + f y) = j
    (∃ f, near f) →
    (∀ f, near f → ∃ B : Set ℕ, D ∈ B ∧ b ∉ B ∧ ∀ i j, i ∈ B → arc f i j → j ∈ B) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ m) ∧
      ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (g x) (g y) = d

/-- A width route exists with a shorter incoming edge, but for every
near labeling and every transfer covering the deficit a mirror pair has
an odd number of marked edges on its path. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → let m := T.edgeFinset.card
    ∀ b ∈ Finset.Icc 1 m, let D := m+2-b
    let near := fun f : V → ℕ => Function.Injective f ∧ (∀ x, f x ≤ m) ∧
      (∀ d ∈ Finset.Icc 1 m, d ≠ b → ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d) ∧
      (¬ ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = b) ∧
      ∃ x y u v, T.Adj x y ∧ T.Adj u v ∧ s(x,y) ≠ s(u,v) ∧
        Nat.dist (f x) (f y) = D ∧ Nat.dist (f u) (f v) = D
    let arc := fun (f : V → ℕ) i j => ∃ x y, T.Adj x y ∧
      Nat.dist (f x) (f y) = i ∧ Nat.dist m (f x + f y) = j
    let valid := fun (f : V → ℕ) (S : Set (Sym2 V)) =>
      (∃ x y, T.Adj x y ∧ s(x,y) ∉ S ∧ Nat.dist (f x) (f y) = D) ∧
      (∃ x y, T.Adj x y ∧ s(x,y) ∈ S ∧ Nat.dist m (f x + f y) = b) ∧
      ∀ x y, T.Adj x y → s(x,y) ∈ S → Nat.dist (f x) (f y) ≠ D →
        ∃ u v, T.Adj u v ∧ s(u,v) ∈ S ∧ Nat.dist m (f u + f v) = Nat.dist (f x) (f y)
    (∃ f, near f ∧ Relation.ReflTransGen (arc f) D b ∧
      (∃ t, 0 < t ∧ t+2 ≤ D ∧ arc f t b) ∧ ∃ S, valid f S) →
    (∀ f S, near f → valid f S →
      ∃ x y, f x + f y = m ∧ ∃ p : T.Walk x y, p.IsPath ∧
        (p.edges.filter (fun e => decide (e ∈ S))).length % 2 = 1) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ m) ∧
      ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (g x) (g y) = d

theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R2.H2 := by
  intro closed blocked V _ _ T _ tree m b hb f₀ inj bound cover miss pair
  let D := m+2-b
  let near := fun f : V → ℕ => Function.Injective f ∧ (∀ x, f x ≤ m) ∧
      (∀ d ∈ Finset.Icc 1 m, d ≠ b → ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d) ∧
      (¬ ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = b) ∧
      ∃ x y u v, T.Adj x y ∧ T.Adj u v ∧ s(x,y) ≠ s(u,v) ∧
        Nat.dist (f x) (f y) = D ∧ Nat.dist (f u) (f v) = D
  let arc := fun (f : V → ℕ) i j => ∃ x y, T.Adj x y ∧
      Nat.dist (f x) (f y) = i ∧ Nat.dist m (f x + f y) = j
  have start : near f₀ := ⟨inj,bound,cover,miss,pair⟩
  by_cases reach : ∃ f, near f ∧ Relation.ReflTransGen (arc f) D b
  · obtain ⟨f,hf,path⟩ := reach
    have neq : b ≠ D := by
      intro eq
      obtain ⟨x,y,_,_,adj,_,_,w,_⟩ := hf.2.2.2.2
      exact hf.2.2.2.1 ⟨x,y,adj,w.trans eq.symm⟩
    obtain ⟨S,valid⟩ := marking T f m D b hf.2.2.2.2 path neq
    obtain ⟨u,v,adj,_,hit⟩ := valid.2.1
    have short : ∃ t, 0 < t ∧ t+2 ≤ D ∧ arc f t b := by
      have distinct : f u ≠ f v := hf.1.ne adj.ne
      have size := width_sum_bound m (f u) (f v) (hf.2.1 u) (hf.2.1 v)
      rw [hit] at size
      refine ⟨Nat.dist (f u) (f v),?_,?_,u,v,adj,rfl,hit⟩
      · unfold Nat.dist
        omega
      · dsimp [D]
        omega
    by_contra fail
    apply fail
    refine blocked T tree b hb ⟨f,hf,path,short,S,valid⟩ ?_
    intro g A hg good
    by_contra! no
    apply fail
    exact repair T tree m D b g hg.1 hg.2.1 hg.2.2.1 A good no
  · refine closed T tree b hb ⟨f₀,start⟩ ?_
    intro f hf
    exact ⟨{i | Relation.ReflTransGen (arc f) D i},Relation.ReflTransGen.refl,
      fun path => reach ⟨f,hf,path⟩,fun _ _ path e => Relation.ReflTransGen.tail path e⟩

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R2_H2_R2
