import OMAReductions.R_Green31_green_31_variants_abelian_R2
import Mathlib

/-!
# Alteration by distinct forbidden supports for Green's abelian problem

Count each support only once. Two diagonal representations are harmless,
but a diagonal and a distinct pair with equal sums give a triple.
Uniform sampling uses the number of extensions of a fixed support to a
k-subset. A strict inequality incorporates the integer rounding gain.
-/
-- Credit: @ihor-sokoliuk

open Finset

namespace OMA.R_Green31_green_31_variants_abelian_R2_H2_R3

/-- Open input: a pool with a sufficiently small conflict budget at some sample size. -/
def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (r : ℕ) (d : Fin r → ℕ),
    (∀ i, 2 ≤ d i) → Nonempty (G ≃+ ((i : Fin r) → ZMod (d i))) →
      2500 * (∏ i, (d i + 1) / 2) < Fintype.card G →
      ∃ (P : Finset G) (E : ℕ → Finset (Finset G)) (k m : ℕ),
        (∀ (j : ℕ) (T : Finset G), T ∈ E j ↔ T ⊆ P ∧ T.card = j ∧
          ∃ a b c d : G, T = {a, b, c, d} ∧ a + b = c + d ∧
            ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨ (a = b ∧ c = d))) ∧
        k ≤ P.card ∧ 0.01 * Real.sqrt (Fintype.card G) ≤ (m : ℝ) ∧
        (E 3).card * (if 3 ≤ k then (P.card - 3).choose (k - 3) else 0) +
        (E 4).card * (if 4 ≤ k then (P.card - 4).choose (k - 4) else 0) +
        m * P.card.choose k < (k + 1) * P.card.choose k

/-- Uniform sampling and deletion in a hypergraph of triples and quadruples. -/
def H2 : Prop :=
  ∀ (G : Type) [DecidableEq G] (P : Finset G) (E : ℕ → Finset (Finset G)) (k m : ℕ),
    (∀ j, j = 3 ∨ j = 4 → ∀ T ∈ E j, T ⊆ P ∧ T.card = j) → k ≤ P.card →
    (E 3).card * (if 3 ≤ k then (P.card - 3).choose (k - 3) else 0) +
        (E 4).card * (if 4 ≤ k then (P.card - 4).choose (k - 4) else 0) +
        m * P.card.choose k < (k + 1) * P.card.choose k →
    ∃ S : Finset G, S ⊆ P ∧ m ≤ S.card ∧
      ∀ j, j = 3 ∨ j = 4 → ∀ T ∈ E j, ¬ T ⊆ S

/-- Cancellation excludes every smaller support, including in groups with 2-torsion. -/
theorem support_sizes {G : Type} [AddCommGroup G] [DecidableEq G] {a b c d : G}
    (he : a + b = c + d)
    (bad : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨ (a = b ∧ c = d))) :
    ({a, b, c, d} : Finset G).card = 3 ∨ ({a, b, c, d} : Finset G).card = 4 := by
  have ac : a ≠ c := by
    rintro rfl
    exact bad (.inl ⟨rfl, add_left_cancel he⟩)
  have ad : a ≠ d := by
    rintro rfl
    rw [add_comm c a] at he
    exact bad (.inr (.inl ⟨rfl, add_left_cancel he⟩))
  have bc : b ≠ c := by
    rintro rfl
    rw [add_comm a b] at he
    exact ad (add_left_cancel he)
  have bd : b ≠ d := by
    rintro rfl
    exact ac (add_right_cancel he)
  by_cases ab : a = b
  · subst b
    have cd : c ≠ d := fun h => bad (.inr (.inr ⟨rfl, h⟩))
    left
    simp [ac, ad, cd]
  by_cases cd : c = d
  · subst d
    left
    simp [ab, ac, bc]
  right
  simp [ab, ac, ad, bc, bd, cd]

theorem extract {G : Type} [AddCommGroup G] [DecidableEq G]
    (alter : H2) (P : Finset G) (E : ℕ → Finset (Finset G)) (k m : ℕ)
    (spec : ∀ (j : ℕ) (T : Finset G), T ∈ E j ↔ T ⊆ P ∧ T.card = j ∧
      ∃ a b c d : G, T = {a, b, c, d} ∧ a + b = c + d ∧
        ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨ (a = b ∧ c = d)))
    (hk : k ≤ P.card) (budget : (E 3).card * (if 3 ≤ k then (P.card - 3).choose (k - 3) else 0) +
        (E 4).card * (if 4 ≤ k then (P.card - 4).choose (k - 4) else 0) +
        m * P.card.choose k < (k + 1) * P.card.choose k) :
    ∃ S : Finset G, S ⊆ P ∧ m ≤ S.card ∧ Green31.IsGroupSidon (S : Set G) := by
  obtain ⟨S, sub, size, free⟩ := alter G P E k m
    (fun j _ T ht => ⟨((spec j T).mp ht).1, ((spec j T).mp ht).2.1⟩) hk budget
  refine ⟨S, sub, size, ?_⟩
  intro a b c d ha hb hc hd he
  by_contra bad
  let T : Finset G := {a, b, c, d}
  have ts : T ⊆ S := by
    simp only [T, insert_subset_iff, singleton_subset_iff]
    exact ⟨ha, hb, hc, hd⟩
  exact free T.card (support_sizes he bad) T
    ((spec _ _).mpr ⟨ts.trans sub, rfl, a, b, c, d, rfl, he, bad⟩) ts

/-- A Sidon pool has no forbidden supports of any size. -/
theorem converse (sol : OMA.R_Green31_green_31_variants_abelian_R2.H2) : H1 := by
  intro G _ _ _ r d hd iso large
  obtain ⟨P, sid, size⟩ := sol G r d hd iso large
  refine ⟨P, fun _ => ∅, P.card, P.card, ?_, le_rfl, size, ?_⟩
  · intro j T
    constructor
    · simp
    · rintro ⟨sub, _, a, b, c, d, rfl, he, bad⟩
      simp only [insert_subset_iff, singleton_subset_iff] at sub
      exact False.elim (bad (sid sub.1 sub.2.1 sub.2.2.1 sub.2.2.2 he))
  · simp

theorem main : H1 → H2 → OMA.R_Green31_green_31_variants_abelian_R2.H2 := by
  classical
  intro pools alter G _ _ r d hd iso large
  obtain ⟨P, E, k, m, spec, hk, size, budget⟩ := pools G r d hd iso large
  obtain ⟨S, _, hm, sid⟩ := extract alter P E k m spec hk budget
  exact ⟨S, sid, size.trans (by exact_mod_cast hm)⟩

end OMA.R_Green31_green_31_variants_abelian_R2_H2_R3

