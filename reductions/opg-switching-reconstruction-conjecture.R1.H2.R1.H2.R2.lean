import OMAReductions.R_opg_switching_reconstruction_conjecture_R1_H2_R1

-- Reduction opg-switching-reconstruction-conjecture.R1.H2.R1.H2.R2 of the reducible moment case.
-- Credit: @ihor-sokoliuk
-- Uses switch_adj, switch_twice, partner_of_card and partner_moments from
-- https://github.com/lefttosolve2/open-math-agents/pull/179843

/-!
Each card of a nonisomorphic mate yields a two-vertex switch containing
the card center. Different unordered pairs give different labelled copies
in order at least five. We count these copies with the exact correction
for centers whose choices are not reciprocated.
-/

namespace OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R1_H2_R2

open OMA.S_opg_switching_reconstruction_conjecture
open scoped Classical
noncomputable section

/-- Exact number of distinct two-vertex switches specified by a partner function. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    5 ≤ Fintype.card V → ∀ f : V → V, (∀ x, x ≠ f x) →
      2 * (Finset.univ.image (fun x => switch (switch G x) (f x))).card =
        Fintype.card V + (Finset.univ.filter (fun x => f (f x) ≠ x)).card

/-- It remains to handle a mate with a covering family of at least n/2
distinct labelled copies, invisible at every moment along each chosen pair. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    16 ≤ Fintype.card V → Fintype.card V % 4 = 0 →
    ∀ (A : Matrix V V ℚ), (∀ x y, A x y = if x=y then 0 else if G.Adj x y then 1 else -1) →
    ∀ u v : V, u ≠ v → ¬ Irreducible A.charpoly →
    (∀ r < Fintype.card V, (∑ x, ∑ y, (if x=u ∨ x=v then (1 : ℚ) else 0) * (A^r) x y *
      (1-(if y=u ∨ y=v then (1 : ℚ) else 0))) = 0) →
    (∃ σ : V ≃ V, ∀ x, Nonempty (switch G x ≃g switch (switch (switch G u) v) (σ x))) →
    (∃ f : V → V,
      (∀ x, x ≠ f x ∧ Nonempty (switch (switch G x) (f x) ≃g switch (switch G u) v)) ∧
      (∀ (x : V) (r : ℕ), (∑ i, ∑ j, (if i=x ∨ i=f x then (1 : ℚ) else 0) * (A^r) i j *
        (1-(if j=x ∨ j=f x then (1 : ℚ) else 0))) = 0) ∧
      2 * (Finset.univ.image (fun x => switch (switch G x) (f x))).card =
        Fintype.card V + (Finset.univ.filter (fun x => f (f x) ≠ x)).card) →
    Nonempty (G ≃g switch (switch G u) v)

variable {V : Type} [Fintype V] [DecidableEq V]

open OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R1 in
theorem partner_cover (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (σ : V ≃ V) (cards : ∀ x, Nonempty (switch G x ≃g switch H (σ x)))
    (hne : ¬ Nonempty (G ≃g H)) :
    ∃ f : V → V, ∀ x, x ≠ f x ∧ Nonempty (switch (switch G x) (f x) ≃g H) := by
  have h (x : V) : ∃ y, Nonempty (switch (switch G x) y ≃g H) := by
    obtain ⟨e⟩ := cards x
    exact partner_of_card G H x (σ x) e
  choose f hf using h
  refine ⟨f, fun x => ⟨?_, hf x⟩⟩
  intro eq
  have pair := hf x
  rw [← eq, switch_twice] at pair
  exact hne pair

/-- The half-order bound and its equality case for any partner selection. -/
theorem count_and_equality (count : H1) (G : SimpleGraph V) [DecidableRel G.Adj]
    (large : 5 ≤ Fintype.card V) (f : V → V) (ne : ∀ x, x ≠ f x) :
    let copies := Finset.univ.image (fun x => switch (switch G x) (f x))
    Fintype.card V ≤ 2 * copies.card ∧
      (2 * copies.card = Fintype.card V ↔ Function.Involutive f) := by
  dsimp only
  rw [count V G large f ne]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  constructor
  · intro e x
    have zero : (Finset.univ.filter (fun y => f (f y) ≠ y)).card = 0 := by omega
    by_contra bad
    have mem : x ∈ Finset.univ.filter (fun y => f (f y) ≠ y) := by simp [bad]
    rw [Finset.card_eq_zero.mp zero] at mem
    exact Finset.notMem_empty x mem
  · intro inv
    simp [inv _]

/-- Arbitrary nonisomorphic mates, with no restriction on the spectrum,
already give large families of labelled copies in both directions. -/
theorem many_copies (count : H1) (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (large : 5 ≤ Fintype.card V) (σ : V ≃ V)
    (cards : ∀ x, Nonempty (switch G x ≃g switch H (σ x)))
    (hne : ¬ Nonempty (G ≃g H)) :
    ∃ f : V → V, (∀ x, x ≠ f x ∧ Nonempty (switch (switch G x) (f x) ≃g H)) ∧
      let copies := Finset.univ.image (fun x => switch (switch G x) (f x))
      Fintype.card V ≤ 2 * copies.card ∧
        (2 * copies.card = Fintype.card V ↔ Function.Involutive f) := by
  obtain ⟨f, hf⟩ := partner_cover G H σ cards hne
  exact ⟨f, hf, count_and_equality count G large f (fun x => (hf x).1)⟩

/-- A family too small to support the covering count forces reconstruction. -/
theorem small_family (count : H1) (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (large : 5 ≤ Fintype.card V) (σ : V ≃ V)
    (cards : ∀ x, Nonempty (switch G x ≃g switch H (σ x)))
    (T : Finset (SimpleGraph V)) (small : 2 * T.card < Fintype.card V)
    (contains : ∀ x y, x ≠ y → Nonempty (switch (switch G x) y ≃g H) →
      switch (switch G x) y ∈ T) :
    Nonempty (G ≃g H) := by
  by_contra hne
  obtain ⟨f, hf, bound, _⟩ := many_copies count G H large σ cards hne
  have sub : Finset.univ.image (fun x => switch (switch G x) (f x)) ⊆ T := by
    intro K hk
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hk
    exact contains x (f x) (hf x).1 (hf x).2
  exact small.not_ge (bound.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card sub)))

/-- If the entire family of possible labelled copies has size at most
half the order, each vertex of a nonisomorphic mate has a unique partner.
Changing one choice in the partner function must preserve involutivity. -/
theorem forced_matching (count : H1) (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (large : 5 ≤ Fintype.card V)
    (σ : V ≃ V) (cards : ∀ x, Nonempty (switch G x ≃g switch H (σ x)))
    (hne : ¬ Nonempty (G ≃g H))
    (T : Finset (SimpleGraph V)) (small : 2 * T.card ≤ Fintype.card V)
    (contains : ∀ x y, x ≠ y → Nonempty (switch (switch G x) y ≃g H) →
      switch (switch G x) y ∈ T) :
    ∃ f : V → V, Function.Involutive f ∧ ∀ x y,
      (x ≠ y ∧ Nonempty (switch (switch G x) y ≃g H)) ↔ y = f x := by
  have inv (g : V → V)
      (hg : ∀ x, x ≠ g x ∧ Nonempty (switch (switch G x) (g x) ≃g H)) :
      Function.Involutive g := by
    have sub : Finset.univ.image (fun x => switch (switch G x) (g x)) ⊆ T := by
      intro K hk
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hk
      exact contains x (g x) (hg x).1 (hg x).2
    obtain ⟨bound, eq⟩ := count_and_equality count G large g (fun x => (hg x).1)
    exact eq.mp (le_antisymm ((Nat.mul_le_mul_left 2 (Finset.card_le_card sub)).trans small) bound)
  obtain ⟨f, hf⟩ := partner_cover G H σ cards hne
  refine ⟨f, inv f hf, fun x y => ⟨?_, ?_⟩⟩
  · intro hy
    let g : V → V := fun z => if z = x then y else f z
    have hg : ∀ z, z ≠ g z ∧ Nonempty (switch (switch G z) (g z) ≃g H) := by
      intro z
      by_cases e : z = x
      · subst z
        simpa [g] using hy
      · simpa [g, e] using hf z
    have rev : f y = x := by simpa [g, Ne.symm hy.1] using inv g hg x
    exact ((inv f hf) y).symm.trans (congrArg f rev)
  · rintro rfl
    exact hf x

theorem main : H1 → H2 → OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R1.H2 := by
  intro count residual V _ _ G _ large div A hA u v uv red moments deck
  by_cases already : Nonempty (G ≃g switch (switch G u) v)
  · exact already
  apply residual V G large div A hA u v uv red moments deck
  obtain ⟨σ, cards⟩ := deck
  obtain ⟨f, hf⟩ := partner_cover G (switch (switch G u) v) σ cards already
  refine ⟨f, hf, ?_, count V G (by omega) f (fun x => (hf x).1)⟩
  let S := fun T : SimpleGraph V => Matrix.of (fun i j : V =>
    if i=j then (0 : ℚ) else if T.Adj i j then 1 else -1)
  have hS (T : SimpleGraph V) (i j : V) :
      S T i j = if i=j then 0 else if T.Adj i j then 1 else -1 := rfl
  have AG : A = S G := by
    ext i j
    rw [hA, hS]
    by_cases adj : G.Adj i j <;> simp [adj]
  intro x r
  obtain ⟨partner⟩ := (hf x).2
  rw [AG]
  exact OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R1.partner_moments hS G (switch (switch G u) v)
    (by omega) σ cards x (f x) (hf x).1 partner r

end

end OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R1_H2_R2
