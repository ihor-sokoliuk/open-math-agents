import OMAReductions.R_Erdos1174_erdos_1174_parts_i_R1_H2_R1

/-!
# Coloring edges by the later link at their smaller endpoint

A symmetric relation of countable local degree has countable connected components.
Inject each component into the natural numbers independently. Apply this coloring
to the graph on later neighbors of each vertex. The minimum vertex of a triangle
then sees distinct colors on the two incident edges.
-/
-- Credit: @ihor-sokoliuk

open Set Relation

theorem OMA.countable_reachable {V : Type} {R : V → V → Prop}
    (hc : ∀ x, Set.Countable {y | R x y}) (x : V) :
    Set.Countable {y | ReflTransGen R x y} := by
  let B : ℕ → Set V := Nat.rec {x} (fun _ A => ⋃ u ∈ A, {v | R u v})
  have hB (n) : (B n).Countable := by
    induction n with
    | zero => exact countable_singleton x
    | succ n ih => exact ih.biUnion fun u _ => hc u
  apply (countable_iUnion hB).mono
  intro y hy
  change ReflTransGen R x y at hy
  induction hy with
  | refl => exact mem_iUnion.mpr ⟨0, show x ∈ ({x} : Set V) from rfl⟩
  | @tail u v _ huv ih =>
    obtain ⟨n, hn⟩ := mem_iUnion.mp ih
    exact mem_iUnion.mpr ⟨n+1, mem_iUnion₂.mpr ⟨u, hn, huv⟩⟩

theorem OMA.local_coloring {V : Type} (R : V → V → Prop)
    (hs : ∀ x y, R x y → R y x) (hc : ∀ x, Set.Countable {y | R x y}) :
    ∃ f : V → ℕ, ∀ x y, R x y → x ≠ y → f x ≠ f y := by
  classical
  let C (x : V) : {S : Set V // S.Countable} :=
    ⟨{y | ReflTransGen R x y}, OMA.countable_reachable hc x⟩
  choose F hF using fun S : {S : Set V // S.Countable} =>
    countable_iff_exists_injOn.mp S.2
  refine ⟨fun x => F (C x) x, ?_⟩
  intro x y h hne heq
  have he : C x = C y := by
    apply Subtype.ext
    ext z
    exact ⟨fun hx => (ReflTransGen.single (hs x y h)).trans hx,
      fun hy => (ReflTransGen.single h).trans hy⟩
  change F (C x) x = F (C y) y at heq
  rw [← he] at heq
  exact hne (hF (C x) ReflTransGen.refl
    (ReflTransGen.single h) heq)

theorem OMA.solution : OMA.R_Erdos1174_erdos_1174_parts_i_R1_H2_R1.H2 := by
  intro V _ D hs hi hc
  let L (x y z : V) := x < y ∧ D x y ∧ x < z ∧ D x z ∧ D y z
  have hsym (x y z : V) (h : L x y z) : L x z y :=
    ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, hs y z h.2.2.2.2⟩
  have hct (x y : V) : Set.Countable {z | L x y z} := by
    by_cases h : x < y ∧ D x y
    · exact (hc x y h.1 h.2).mono fun z hz => hz.2.2
    · exact countable_empty.mono fun _ hz => (h ⟨hz.1, hz.2.1⟩).elim
  choose f hf using fun x => OMA.local_coloring (L x) (hsym x) (hct x)
  let g (x y : V) := f (min x y) (max x y)
  have hg (x y : V) : g x y = g y x := by
    unfold g
    rw [min_comm, max_comm]
  have hne {u v} (h : D u v) : u ≠ v := by
    rintro rfl
    exact hi u h
  have sep {x y z : V} (hxy : D x y) (hyz : D y z) (hxz : D x z)
      (h1 : x ≤ y) (h2 : x ≤ z) : g x y ≠ g x z := by
    simp only [g, min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2]
    exact hf x y z ⟨lt_of_le_of_ne h1 (hne hxy), hxy, lt_of_le_of_ne h2 (hne hxz),
      hxz, hyz⟩ (hne hyz)
  refine ⟨g, hg, ?_⟩
  intro x y z hxy hyz hxz h1 h2
  by_cases hx : x ≤ y ∧ x ≤ z
  · exact sep hxy hyz hxz hx.1 hx.2 (h1.trans h2)
  by_cases hy : y ≤ x ∧ y ≤ z
  · exact sep (hs x y hxy) hxz hyz hy.1 hy.2 ((hg y x).trans h1)
  have hz : z ≤ x ∧ z ≤ y := by
    rcases le_total x y with h|h
    · have h' := le_of_not_ge (show ¬ x ≤ z from fun hh => hx ⟨h, hh⟩)
      exact ⟨h', h'.trans h⟩
    · have h' := le_of_not_ge (show ¬ y ≤ z from fun hh => hy ⟨h, hh⟩)
      exact ⟨h'.trans h, h'⟩
  exact sep (hs x z hxz) hxy (hs y z hyz) hz.1 hz.2
    ((hg z x).trans (h2.symm.trans (hg y z)))
