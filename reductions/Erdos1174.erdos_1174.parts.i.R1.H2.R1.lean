import OMAReductions.R_Erdos1174_erdos_1174_parts_i_R1

/-!
# Removing a countable family of sparse error layers

Every four-clique of the starting Ramsey graph must meet a marked edge. Marked
edges carry natural-number tags. Within each tag we allow a partition into
continuum many pieces, with no constraints between pieces. Inside a piece
only the links on later vertices need countable degrees.

First differing digits handle edges between pieces. A single countable
palette then keeps all the tags, digit colors, internal colors and the proposed
coloring of the unmarked graph simultaneously. Its monochromatic triangle
must be entirely unmarked.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_Erdos1174_erdos_1174_parts_i_R1_H2_R1

/-- Find a Ramsey graph with a marked edge in every four-clique. A tag of
none means unmarked. Each layer k may use its own binary labels. -/
def H1 : Prop :=
  ∃ (V : Type) (_ : LinearOrder V) (E : V → V → Prop)
    (tag : V → V → Option ℕ) (label : ℕ → V → ℕ → Bool),
    (∀ u v, E u v → E v u) ∧ (∀ u, ¬ E u u) ∧ (∀ u v, tag u v = tag v u) ∧
    (∀ a b c d, E a b → E a c → E a d → E b c → E b d → E c d →
      tag a b ≠ none ∨ tag a c ≠ none ∨ tag a d ≠ none ∨
      tag b c ≠ none ∨ tag b d ≠ none ∨ tag c d ≠ none) ∧
    (∀ k : ℕ,
      let D (u v : V) := E u v ∧ tag u v = some k ∧ label k u = label k v
      ∀ x y, x < y → D x y → Set.Countable {z | x < z ∧ D x z ∧ D y z}) ∧
    ∀ c : V → V → ℕ, (∀ u v, c u v = c v u) →
      ∃ x y z : V, E x y ∧ E y z ∧ E x z ∧ c x y = c y z ∧ c y z = c x z

/-- Countably sparse forward links suffice for a countable edge coloring
that avoids monochromatic triangles. -/
def H2 : Prop :=
  ∀ (V : Type) [LinearOrder V] (D : V → V → Prop),
    (∀ u v, D u v → D v u) → (∀ u, ¬ D u u) →
    (∀ x y, x < y → D x y → Set.Countable {z | x < z ∧ D x z ∧ D y z}) →
    ∃ g : V → V → ℕ, (∀ u v, g u v = g v u) ∧
      ∀ x y z, D x y → D y z → D x z → g x y = g y z → g y z ≠ g x z

/-- A countable color on pairs of binary sequences. The special color none
means equality. Three pairwise different bits at one index are impossible. -/
theorem digit_color :
    ∃ d : (ℕ → Bool) → (ℕ → Bool) → Option ℕ,
      (∀ x y, d x y = d y x) ∧
      ∀ x y z, d x y = d y z → d y z = d x z → x = y ∧ y = z := by
  classical
  let d (x y : ℕ → Bool) :=
    if h : ∃ i, x i ≠ y i then some (Nat.find h) else none
  have heq (x y) (h : d x y = none) : x = y := by
    funext i
    by_contra hne
    simp [d, show ∃ i, x i ≠ y i from ⟨i, hne⟩] at h
  have hbit (x y i) (h : d x y = some i) : x i ≠ y i := by
    unfold d at h
    split at h
    · rename_i hex
      rw [← Option.some.inj h]
      exact Nat.find_spec hex
    · contradiction
  refine ⟨d, ?_, ?_⟩
  · intro x y
    by_cases h : ∃ i, x i ≠ y i
    · have h' : ∃ i, y i ≠ x i := by simpa only [ne_comm] using h
      unfold d
      rw [dif_pos h, dif_pos h']
      exact congrArg some (Nat.find_congr' (fun {_} => ne_comm))
    · have h' : ¬ ∃ i, y i ≠ x i := by simpa only [ne_comm] using h
      simp [d, h, h']
  · intro x y z hxy hyz
    cases h : d y z with
    | none => exact ⟨heq _ _ (hxy.trans h), heq _ _ h⟩
    | some i =>
      have h1 := hbit x y i (hxy.trans h)
      have h2 := hbit y z i h
      have h3 := hbit x z i (hyz.symm.trans h)
      cases hx : x i <;> cases hy : y i <;> cases hz : z i <;>
        simp_all only [Bool.false_eq_true, not_true_eq_false, ne_eq, not_false_eq_true]

/-- A countable palette can record auxiliary information together with an
arbitrary proposed coloring of a subgraph. -/
theorem refine_palette {V A : Type} [Countable A] {E : V → V → Prop}
    (hr : ∀ c : V → V → ℕ, (∀ u v, c u v = c v u) →
      ∃ x y z : V, E x y ∧ E y z ∧ E x z ∧ c x y = c y z ∧ c y z = c x z)
    (F : V → V → A) (hs : ∀ u v, F u v = F v u) :
    ∃ x y z : V, E x y ∧ E y z ∧ E x z ∧ F x y = F y z ∧ F y z = F x z := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat A
  obtain ⟨x, y, z, hxy, hyz, hxz, h, h'⟩ :=
    hr (fun u v => e (F u v)) (fun u v => congrArg e (hs u v))
  exact ⟨x, y, z, hxy, hyz, hxz, he h, he h'⟩

/-- Removing all marked layers preserves the full countable Ramsey property. -/
theorem remove_layers (hc : H2) {V : Type} [LinearOrder V]
    (E : V → V → Prop) (tag : V → V → Option ℕ) (label : ℕ → V → ℕ → Bool)
    (hs : ∀ u v, E u v → E v u) (hi : ∀ u, ¬ E u u) (ht : ∀ u v, tag u v = tag v u)
    (hsparse : ∀ k : ℕ,
      let D (u v : V) := E u v ∧ tag u v = some k ∧ label k u = label k v
      ∀ x y, x < y → D x y → Set.Countable {z | x < z ∧ D x z ∧ D y z})
    (hr : ∀ c : V → V → ℕ, (∀ u v, c u v = c v u) →
      ∃ x y z : V, E x y ∧ E y z ∧ E x z ∧ c x y = c y z ∧ c y z = c x z) :
    ∀ c : V → V → ℕ, (∀ u v, c u v = c v u) →
      ∃ x y z : V, E x y ∧ E y z ∧ E x z ∧
        tag x y = none ∧ tag y z = none ∧ tag x z = none ∧
        c x y = c y z ∧ c y z = c x z := by
  let D (k : ℕ) (u v : V) := E u v ∧ tag u v = some k ∧ label k u = label k v
  have hD (k) (u v) (h : D k u v) : D k v u :=
    ⟨hs u v h.1, (ht v u).trans h.2.1, h.2.2.symm⟩
  choose g hg havoid using fun k => hc V (D k) (hD k) (fun u h => hi u h.1) (hsparse k)
  obtain ⟨d, hd, hdigit⟩ := digit_color
  intro c hsym
  let F (u v : V) :=
    let k := (tag u v).getD 0
    (tag u v, c u v, d (label k u) (label k v), g k u v)
  have hF (u v) : F u v = F v u := by
    dsimp only [F]
    rw [ht u v, hsym u v, hd, hg]
  obtain ⟨x, y, z, hxy, hyz, hxz, h, h'⟩ := refine_palette hr F hF
  simp only [F, Prod.mk.injEq] at h h'
  obtain ⟨t1, c1, d1, g1⟩ := h
  obtain ⟨t2, c2, d2, g2⟩ := h'
  cases t : tag y z with
  | none =>
    exact ⟨x, y, z, hxy, hyz, hxz, t1.trans t, t, t2.symm.trans t, c1, c2⟩
  | some k =>
    have txy := t1.trans t
    have txz := t2.symm.trans t
    simp only [txy, txz, t, Option.getD_some] at d1 d2 g1 g2
    obtain ⟨lxy, lyz⟩ := hdigit _ _ _ d1 d2
    exact (havoid k x y z ⟨hxy, txy, lxy⟩ ⟨hyz, t, lyz⟩
      ⟨hxz, txz, lxy.trans lyz⟩ g1 g2).elim

theorem main : H1 → H2 → OMA.R_Erdos1174_erdos_1174_parts_i_R1.H2 := by
  rintro ⟨V, _, E, tag, label, hs, hi, ht, hhit, hsparse, hr⟩ hc
  refine ⟨V, fun u v => E u v ∧ tag u v = none,
    fun u v h => ⟨hs u v h.1, (ht v u).trans h.2⟩, fun u h => hi u h.1, ?_, ?_⟩
  · intro a b c d hab hac had hbc hbd hcd
    rcases hhit a b c d hab.1 hac.1 had.1 hbc.1 hbd.1 hcd.1 with h|h|h|h|h|h
    · exact h hab.2
    · exact h hac.2
    · exact h had.2
    · exact h hbc.2
    · exact h hbd.2
    · exact h hcd.2
  · intro c hsym
    obtain ⟨x, y, z, hxy, hyz, hxz, txy, tyz, txz, c1, c2⟩ :=
      remove_layers hc E tag label hs hi ht hsparse hr c hsym
    exact ⟨x, y, z, ⟨hxy, txy⟩, ⟨hyz, tyz⟩, ⟨hxz, txz⟩, c1, c2⟩

end OMA.R_Erdos1174_erdos_1174_parts_i_R1_H2_R1
