import OMAReductions.R_opg_strong_edge_colouring_conjecture_R1_H2_R2_H2_R1

/-! Kempe exchange for complete colour classes in a minimal conflict obstruction. -/
namespace OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R2_H2_R1

section
open Relation
variable {A : Type} {m : ℕ}

def Proper (R : A → A → Prop) (K : Finset A) (c : A → Fin m) :=
  ∀ x ∈ K, ∀ y ∈ K, R x y → c x ≠ c y

def TwoStep (R : A → A → Prop) (L : Finset A) (c : A → Fin m) (a b : Fin m) (u v : A) :=
  R u v ∧ (u ∈ L ∧ (c u=a ∨ c u=b)) ∧ (v ∈ L ∧ (c v=a ∨ c v=b))

def Joined (R : A → A → Prop) (L : Finset A) (e : A) (c : A → Fin m) (a b : Fin m) :=
  ∃ x ∈ L, ∃ y ∈ L, R e x ∧ R e y ∧ c x=a ∧ c y=b ∧
    ReflTransGen (TwoStep R L c a b) x y

/-- In a proper colouring of L, simultaneously swap the components
meeting an a-coloured neighbour. This works for repeated colours too. -/
theorem swap_components {R : A → A → Prop} (hs : (∀ ⦃x y⦄, R x y → R y x)) {L : Finset A} {e : A}
    {c : A → Fin m} (hc : Proper R L c) {a b : Fin m} (hab : a ≠ b)
    (sep : ¬ Joined R L e c a b) :
    ∃ C : A → Fin m, Proper R L C ∧ ∀ y ∈ L, R e y → C y ≠ a := by
  classical
  let U (y : A) := ∃ x ∈ L, R e x ∧ c x=a ∧ ReflTransGen (TwoStep R L c a b) x y
  let σ := Equiv.swap a b
  let C (x : A) := if U x then σ (c x) else c x
  have self {x : A} (hx : x∈L) (he : R e x) (ha : c x=a) : U x :=
    ⟨x,hx,he,ha,.refl⟩
  have active {x : A} (hx : U x) : x∈L ∧ (c x=a ∨ c x=b) := by
    obtain ⟨z,hz,_,ha,path⟩ := hx
    cases path with
    | refl => exact ⟨hz,Or.inl ha⟩
    | tail _ h => exact h.2.2
  have cross {x y : A} (hx : U x) (hy : ¬ U y) (hL : y∈L) (hr : R x y) :
      σ (c y)=c y := by
    have outside : ¬ (c y=a ∨ c y=b) := by
      intro hcol
      have hactive := active hx
      obtain ⟨z,hz,he,ha,path⟩ := hx
      exact hy ⟨z,hz,he,ha,path.tail ⟨hr,hactive,hL,hcol⟩⟩
    exact Equiv.swap_apply_of_ne_of_ne (fun h => outside (Or.inl h)) (fun h => outside (Or.inr h))
  refine ⟨C,?_,?_⟩
  · intro x hx y hy hr
    have hne := hc x hx y hy hr
    have hinj : σ (c x) ≠ σ (c y) := fun h => hne (σ.injective h)
    by_cases ux : U x <;> by_cases uy : U y
    · simpa [C,ux,uy] using hinj
    · rw [cross ux uy hy hr] at hinj
      simpa [C,ux,uy] using hinj
    · rw [cross uy ux hx (hs hr)] at hinj
      simpa [C,ux,uy] using hinj
    · simpa [C,ux,uy] using hne
  · intro y hy he
    by_cases uy : U y
    · have hnb : c y ≠ b := by
        intro hb
        obtain ⟨x,hx,hex,ha,path⟩ := uy
        exact sep ⟨x,hx,y,hy,hex,he,ha,hb,path⟩
      have hcol := ((active uy).2).resolve_right hnb
      simpa [C,uy,σ,hcol] using hab.symm
    · simpa [C,uy] using (fun h => uy (self hy he h) : c y ≠ a)

variable [DecidableEq A]

theorem extend_missing {R : A → A → Prop} (hs : (∀ ⦃x y⦄, R x y → R y x)) (hi : ∀ x, ¬ R x x)
    {K : Finset A} {e : A} {c : A → Fin m} (hc : Proper R (K.erase e) c) {a : Fin m}
    (missing : ∀ y ∈ K.erase e, R e y → c y ≠ a) : ∃ C : A → Fin m, Proper R K C := by
  refine ⟨fun x => if x=e then a else c x,?_⟩
  intro x hx y hy hr
  by_cases ex : x=e <;> by_cases ey : y=e
  · exact False.elim (hi e (by simpa only [ex,ey] using hr))
  · subst x
    simpa [ey] using (missing y (Finset.mem_erase.mpr ⟨ey,hy⟩) hr).symm
  · subst y
    simpa [ex] using missing x (Finset.mem_erase.mpr ⟨ex,hx⟩) (hs hr)
  · simpa [ex,ey] using hc _ (Finset.mem_erase.mpr ⟨ex,hx⟩) _ (Finset.mem_erase.mpr ⟨ey,hy⟩) hr

/-- Each pair of neighbour colour classes has joined representatives
whenever the remaining vertex cannot be coloured, unique or otherwise. -/
theorem every_pair {R : A → A → Prop} (hs : (∀ ⦃x y⦄, R x y → R y x)) (hi : ∀ x, ¬ R x x)
    {K : Finset A} (bad : ¬ ∃ C : A → Fin m, Proper R K C) {e : A}
    {c : A → Fin m} (hc : Proper R (K.erase e) c) {a b : Fin m} (hab : a ≠ b) :
    Joined R (K.erase e) e c a b := by
  by_contra h
  obtain ⟨C,hC,miss⟩ := swap_components hs hc hab h
  exact bad (extend_missing hs hi hC miss)

theorem every_color {R : A → A → Prop} (hs : (∀ ⦃x y⦄, R x y → R y x)) (hi : ∀ x, ¬ R x x)
    {K : Finset A} (bad : ¬ ∃ C : A → Fin m, Proper R K C) {e : A}
    {c : A → Fin m} (hc : Proper R (K.erase e) c) (a : Fin m) :
    ∃ y ∈ K.erase e, R e y ∧ c y=a := by
  by_contra! h
  exact bad (extend_missing hs hi hc h)
end

section
open Finset Relation
variable {A : Type} [DecidableEq A] {m : ℕ}

/-- A genuine inclusion-minimal noncolourable subset, with a colouring
on every strict subset (in particular on each one-vertex deletion). -/
theorem minimal_bad [Fintype A] (R : A → A → Prop) (hm : 0 < m)
    (bad : ¬ ∃ C : A → Fin m, ∀ x y, R x y → C x ≠ C y) :
    ∃ K : Finset A, K.Nonempty ∧ (¬ ∃ C : A → Fin m, Proper R K C) ∧
      ∀ L : Finset A, L ⊂ K → ∃ C : A → Fin m, Proper R L C := by
  classical
  have some : ∃ n : ℕ, ∃ K : Finset A, K.card=n ∧ ¬ ∃ C : A → Fin m, Proper R K C := by
    refine ⟨univ.card,univ,rfl,?_⟩
    rintro ⟨C,h⟩
    exact bad ⟨C,fun x y hr => h x (mem_univ _) y (mem_univ _) hr⟩
  obtain ⟨K,hsize,hbad⟩ := Nat.find_spec some
  refine ⟨K,?_,hbad,?_⟩
  · by_contra! h
    subst K
    exact hbad ⟨fun _ => ⟨0,hm⟩,by simp [Proper]⟩
  · intro L hL
    by_contra hn
    exact (Nat.find_min some (hsize ▸ (card_lt_card hL))) ⟨L,rfl,hn⟩

theorem transfer : H2 := by
  intro A _ _ R m hm hs hi cut
  by_contra hn
  obtain ⟨K,hK,bad,smaller⟩ := minimal_bad R hm hn
  obtain ⟨e,he,c,hc,a,b,hab,sep⟩ := cut K hK (fun e he => smaller (K.erase e) (erase_ssubset he))
  exact sep (every_pair hs hi bad hc hab)

/-- In particular, unique colour representatives cannot be chosen from
different components; the alternating chain joins these specified roots. -/
theorem unique_pair {R : A → A → Prop} (hs : (∀ ⦃x y⦄, R x y → R y x)) (hi : ∀ x, ¬ R x x)
    {K : Finset A} (bad : ¬ ∃ C : A → Fin m, Proper R K C) {e x y : A}
    {c : A → Fin m} (hc : Proper R (K.erase e) c) {a b : Fin m} (hab : a ≠ b)
    (hx : ∀ z ∈ K.erase e, R e z → c z=a → z=x)
    (hy : ∀ z ∈ K.erase e, R e z → c z=b → z=y) :
    ReflTransGen (TwoStep R (K.erase e) c a b) x y := by
  obtain ⟨u,hu,v,hv,hr,hs',ua,vb,path⟩ := every_pair hs hi bad hc hab
  simpa only [hx u hu hr ua,hy v hv hs' vb] using path

omit [DecidableEq A] in
/-- If every colour occurs, at least 2m−|N| colours are represented
exactly once among the members of N. -/
theorem singleton_count (N : Finset A) (c : A → Fin m)
    (covers : ∀ a, ∃ x ∈ N, c x=a) :
    2*m ≤ N.card + (univ.filter fun a : Fin m => (N.filter fun x => c x=a).card=1).card := by
  classical
  let n (a : Fin m) := (N.filter fun x => c x=a).card
  have positive (a : Fin m) : 0 < n a := by
    obtain ⟨x,hx,he⟩ := covers a
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
  have total : ∑ a, n a = N.card := by
    symm
    exact card_eq_sum_card_fiberwise (fun x (_ : x∈N) => mem_univ (c x))
  have bound (a : Fin m) : 2 ≤ n a + (if n a=1 then 1 else 0) := by
    have := positive a
    split_ifs <;> omega
  have h := sum_le_sum (s:=univ) (fun a _ => bound a)
  rw [sum_add_distrib,total] at h
  simpa [n,mul_comm] using h
end

section
open OMA.S_opg_strong_edge_colouring_conjecture Finset
variable {V : Type} {m : ℕ}

def EdgeConflict (G : SimpleGraph V) (e f : G.edgeSet) :=
  e ≠ f ∧ ∃ x ∈ (e:Sym2 V), ∃ y ∈ (f:Sym2 V), x=y ∨ G.Adj x y

theorem edge_conflict_symm (G : SimpleGraph V) : ∀ ⦃e f⦄, EdgeConflict G e f → EdgeConflict G f e := by
  rintro e f ⟨hne,x,hx,y,hy,why⟩
  exact ⟨hne.symm,y,hy,x,hx,why.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩

theorem actual_strong_iff (G : SimpleGraph V) (c : G.edgeSet → Fin m) :
    IsStrongEdgeColouring G c ↔ ∀ e f, EdgeConflict G e f → c e ≠ c f := by
  constructor
  · rintro h e f ⟨hn,x,hx,y,hy,why⟩ eq
    exact why.elim (h e f hn eq x hx y hy).1 (h e f hn eq x hx y hy).2
  · intro h e f hn eq x hx y hy
    exact ⟨fun z => h e f ⟨hn,x,hx,y,hy,Or.inl z⟩ eq,
      fun z => h e f ⟨hn,x,hx,y,hy,Or.inr z⟩ eq⟩

/-- Explicit critical set in the actual edge graph. Every deletion is
colourable. For every such colouring all colours occur at the root and
every two neighbour classes have joined representatives. -/
theorem actual_obstruction [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : 0 < m) (h : ¬ ∃ c : G.edgeSet → Fin m, IsStrongEdgeColouring G c) :
    ∃ K : Finset G.edgeSet, K.Nonempty ∧
      (¬ ∃ c : G.edgeSet → Fin m, Proper (EdgeConflict G) K c) ∧
      (∀ L : Finset G.edgeSet, L ⊂ K → ∃ c : G.edgeSet → Fin m, Proper (EdgeConflict G) L c) ∧
      ∀ e ∈ K, ∀ c : G.edgeSet → Fin m, Proper (EdgeConflict G) (K.erase e) c →
        (∀ a, ∃ x ∈ K.erase e, EdgeConflict G e x ∧ c x=a) ∧
        ∀ a b, a ≠ b → Joined (EdgeConflict G) (K.erase e) e c a b := by
  classical
  have bad : ¬ ∃ c : G.edgeSet → Fin m, ∀ e f, EdgeConflict G e f → c e ≠ c f := by
    rintro ⟨c,hc⟩
    exact h ⟨c,(actual_strong_iff G c).mpr hc⟩
  obtain ⟨K,ne,unc,smaller⟩ := minimal_bad (EdgeConflict G) hm bad
  refine ⟨K,ne,unc,smaller,fun e _ c hc => ⟨?_,?_⟩⟩
  · exact every_color (edge_conflict_symm G) (fun _ h => h.1 rfl) unc hc
  · exact fun a b hab => every_pair (edge_conflict_symm G) (fun _ h => h.1 rfl) unc hc hab

/-- The singleton-colour count on the actual conflicting neighbours of e. -/
theorem actual_singleton_count [DecidableEq V] (G : SimpleGraph V) {K : Finset G.edgeSet}
    (bad : ¬ ∃ c : G.edgeSet → Fin m, Proper (EdgeConflict G) K c) (e : G.edgeSet)
    [DecidablePred (EdgeConflict G e)] {c : G.edgeSet → Fin m} (hc : Proper (EdgeConflict G) (K.erase e) c) :
    let N := (K.erase e).filter (EdgeConflict G e)
    2*m ≤ N.card + (univ.filter fun a : Fin m => (N.filter fun x => c x=a).card=1).card := by
  dsimp only
  refine singleton_count ((K.erase e).filter (EdgeConflict G e)) c ?_
  intro a
  obtain ⟨x,hx,hr,hcol⟩ := every_color (edge_conflict_symm G) (fun _ h => h.1 rfl) bad hc a
  exact ⟨x,mem_filter.mpr ⟨hx,hr⟩,hcol⟩
end

section
open OMA.S_opg_strong_edge_colouring_conjecture SimpleGraph Finset
open scoped Sym2

/-- Under a proper colouring, edge steps for different unordered colour
pairs are disjoint, even though their sets of vertices may intersect. -/
theorem pair_edge_disjoint {A : Type} [DecidableEq A] {m : ℕ} {R : A → A → Prop}
    {L : Finset A} {c : A → Fin m} (hc : Proper R L c)
    {a b d f : Fin m} (hne : s(a,b) ≠ s(d,f)) {x y : A}
    (h : TwoStep R L c a b x y) : ¬ TwoStep R L c d f x y := by
  rintro ⟨_,hx,hy⟩
  obtain ⟨hr,hx',hy'⟩ := h
  have hcol := hc x hx'.1 y hy'.1 hr
  have pair {a b : Fin m} (hxa : c x=a ∨ c x=b) (hyb : c y=a ∨ c y=b) :
      s(a,b)=s(c x,c y) := by
    rcases hxa with ex | ex <;> rcases hyb with ey | ey
    · exact (hcol (ex.trans ey.symm)).elim
    · rw [ex,ey]
    · rw [ex,ey,Sym2.eq_swap]
    · exact (hcol (ex.trans ey.symm)).elim
  exact hne ((pair hx'.2 hy'.2).trans (pair hx.2 hy.2).symm)

/-- A strong colouring gives a missing root colour on every subset,
hence a separated pair. The structural child is equivalent to the
assigned parent under its exact two original hypotheses. -/
theorem coloring_gives_cut : OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R2.H2 → H1 := by
  intro full V _ _ G _ hd
  dsimp only
  intro hclique hcore K hK _
  obtain ⟨e,he⟩ := hK
  obtain ⟨c,hc⟩ := full V G hd hclique hcore
  let d := G.maxDegree
  let m := if Even d then 5*d^2/4 else (5*d^2+1-2*d)/4
  have htwo : 1 < m := by
    have dmin : 5 ≤ d := hd
    have bound := Nat.mul_le_mul_right d dmin
    dsimp [m]
    split_ifs <;> simp only [pow_two] <;> omega
  have next_color (i : Fin m) : ∃ j : Fin m, j ≠ i := by
    let z : Fin m := ⟨0,by omega⟩
    let o : Fin m := ⟨1,htwo⟩
    by_cases h : i=z
    · refine ⟨o,?_⟩
      rw [h]
      exact fun eq => Nat.one_ne_zero (congrArg Fin.val eq)
    · exact ⟨z,fun eq => h eq.symm⟩
  obtain ⟨b,hb⟩ := next_color (c e)
  have diff {x y : G.edgeSet} (hr : x ≠ y ∧ ∃ u ∈ (x:Sym2 V), ∃ v ∈ (y:Sym2 V), u=v ∨ G.Adj u v) :
      c x ≠ c y := by
    rintro eq
    obtain ⟨hne,u,hu,v,hv,bad⟩ := hr
    exact bad.elim (hc x y hne eq u hu v hv).1 (hc x y hne eq u hu v hv).2
  refine ⟨e,he,c,fun x _ y _ => diff,c e,b,hb.symm,?_⟩
  rintro ⟨x,_,y,_,hex,_,hx,_,_⟩
  exact diff hex hx.symm

theorem residual_iff : H1 ↔ OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R2.H2 :=
  ⟨fun h => main h transfer, coloring_gives_cut⟩
end

end OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R2_H2_R1.H2 := OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R2_H2_R1.transfer
