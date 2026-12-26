import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3_H1_R1
import Mathlib

/-!
# A single moment criterion for tightness

The distribution, sample and odd-prime quantifiers are those of
@Atlascassiel (Syxtek) in R3.H1.R1. The function of rank may depend
on the prime but is fixed across all discriminant cutoffs. Its growth
can be arbitrarily slow. The same criterion is also necessary.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3_H1_R1_H2_R1

open CohenLenstraHeuristics Filter Finset
open scoped Classical NumberField

/-- A uniform unnormalized bound, including the empty samples. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  let ρ (d : ℤ) : ℕ :=
    if h : Squarefree d ∧ d ≠ 1 then
      letI : Fact (Squarefree d) := ⟨h.1⟩
      letI : Fact (d ≠ 1) := ⟨h.2⟩
      let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
      Nat.log p (Nat.card (powMonoidHom p : A →* A).ker)
    else 0
  ∃ w : ℕ → ℕ, Monotone w ∧ (∀ k : ℕ, ∃ r, k ≤ w r) ∧
    ∀ X : ℕ, (∑ d ∈ imagQuadRadicandsUpTo X, w (ρ d)) ≤ 2 * (imagQuadRadicandsUpTo X).card

/-- Tightness of arbitrary finite samples is equivalent to a bounded
average of a single increasing, unbounded function of their statistic. -/
def H2 : Prop :=
  ∀ (α : Type) (S : ℕ → Finset α) (f : α → ℕ) (_ : ∀ᶠ X in atTop, (S X).Nonempty),
    (∃ w : ℕ → ℕ, Monotone w ∧ (∀ k : ℕ, ∃ r, k ≤ w r) ∧
      ∀ X : ℕ, (∑ d ∈ S X, w (f d)) ≤ 2 * (S X).card) ↔
    (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ᶠ X in atTop,
      (((S X).filter fun d => R ≤ f d).card : ℝ) < ε * (S X).card)

theorem eventually_populated :
    ∀ᶠ X in atTop, (imagQuadRadicandsUpTo X).Nonempty := by
  filter_upwards [eventually_ge_atTop 3] with X hx
  have h := mem_filter.mp radicandsUpTo_initial_examples.2.2.2.1
  exact ⟨-3, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by decide⟩,
    h.2.1, h.2.2.trans hx⟩⟩

theorem kernel_power (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Finite G] :
    ∃ r : ℕ, Nat.card (powMonoidHom p : G →* G).ker = p ^ r := by
  apply IsPGroup.iff_card.mp
  intro g
  refine ⟨1, ?_⟩
  rw [pow_one]
  apply Subtype.ext
  exact g.property

theorem counted_tail (S : Finset ℤ) (f : ℤ → ℕ) (B : ℕ → ℤ → Prop)
    (he : ∀ d ∈ S, ∀ r, B r d ↔ f d = r) (h : S.Nonempty) (R : ℕ) (ε : ℝ) :
    |(∑ r ∈ range R, ((S.filter (B r)).card : ℝ) / S.card) - 1| < ε ↔
    ((S.filter fun d => R ≤ f d).card : ℝ) < ε * S.card := by
  have count : (∑ r ∈ range R, (S.filter (B r)).card) =
      (S.filter fun d => f d < R).card := by
    have eq (r : ℕ) : S.filter (B r) = S.filter fun d => f d = r :=
      filter_congr fun d hd => he d hd r
    simp_rw [eq]
    simpa only [mem_range] using sum_card_fiberwise_eq_card_filter S (range R) f
  have split : ((S.filter fun d => f d < R).card : ℝ) +
      ((S.filter fun d => R ≤ f d).card : ℝ) = S.card := by
    exact_mod_cast (show (S.filter fun d => f d < R).card +
      (S.filter fun d => R ≤ f d).card = S.card from by
        simpa only [not_lt] using card_filter_add_card_filter_not (s := S) (fun d => f d < R))
  have pos : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr h
  rw [← Finset.sum_div, ← Nat.cast_sum, count]
  have frac : ((S.filter fun d => f d < R).card : ℝ) / S.card - 1 =
      -(((S.filter fun d => R ≤ f d).card : ℝ) / S.card) := by
    field_simp
    linarith
  rw [frac, abs_neg, abs_of_nonneg (by positivity), div_lt_iff₀ pos]

theorem rank_criterion (test : H2) (p : ℕ) [Fact p.Prime] :
  let ρ (d : ℤ) : ℕ :=
    if h : Squarefree d ∧ d ≠ 1 then
      letI : Fact (Squarefree d) := ⟨h.1⟩
      letI : Fact (d ≠ 1) := ⟨h.2⟩
      let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
      Nat.log p (Nat.card (powMonoidHom p : A →* A).ker)
    else 0
  let B (r : ℕ) (d : ℤ) : Prop := ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    Nat.card (powMonoidHom p : A →* A).ker = p^r
  let P (r X : ℕ) : ℝ := (((imagQuadRadicandsUpTo X).filter (B r)).card : ℝ) /
    (imagQuadRadicandsUpTo X).card
  (∃ w : ℕ → ℕ, Monotone w ∧ (∀ k : ℕ, ∃ r, k ≤ w r) ∧
    ∀ X : ℕ, (∑ d ∈ imagQuadRadicandsUpTo X, w (ρ d)) ≤ 2 * (imagQuadRadicandsUpTo X).card) ↔
  (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ,
      ∀ R ≥ R₀, ∀ᶠ X in atTop, |(∑ r ∈ Finset.range R, P r X)-1| < ε) := by
  intro ρ B P
  have fibers (X : ℕ) (d : ℤ) (hd : d ∈ imagQuadRadicandsUpTo X) (r : ℕ) :
      B r d ↔ ρ d = r := by
    have hs := (mem_filter.mp hd).2.1
    have hn : d ≠ 1 := by
      have := (mem_Icc.mp (mem_filter.mp hd).1).2
      omega
    let _ : Fact (Squarefree d) := ⟨hs⟩
    let _ : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    have eq : ρ d = Nat.log p (Nat.card (powMonoidHom p : A →* A).ker) := by
      dsimp only [ρ]
      rw [dif_pos (show Squarefree d ∧ d ≠ 1 from ⟨hs, hn⟩)]
    rw [eq]
    have hp := (Fact.out : p.Prime).one_lt
    constructor
    · rintro ⟨_, _, h⟩
      change Nat.card (powMonoidHom p : A →* A).ker = p ^ r at h
      rw [h, Nat.log_pow hp]
    · intro e
      refine ⟨hs, hn, ?_⟩
      change Nat.card (powMonoidHom p : A →* A).ker = p ^ r
      obtain ⟨j, hj⟩ := kernel_power p A
      rw [hj, Nat.log_pow hp] at e
      exact e ▸ hj
  rw [test ℤ imagQuadRadicandsUpTo ρ eventually_populated]
  refine forall_congr' fun ε => imp_congr_right fun _ => exists_congr fun R₀ =>
    forall_congr' fun R => imp_congr_right fun _ => eventually_congr ?_
  filter_upwards [eventually_populated] with X hx
  dsimp only [P]
  convert! (counted_tail _ ρ B (fibers X) hx R ε).symm using 1 <;> congr!

theorem necessary (test : H2) (tight : OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3_H1_R1.H2) : H1 := by
  intro p _ hp
  exact (rank_criterion test p).mpr (tight p hp)

theorem main : H1 → H2 → OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3_H1_R1.H2 := by
  intro bound test p _ hp
  exact (rank_criterion test p).mp (bound p hp)

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3_H1_R1_H2_R1

