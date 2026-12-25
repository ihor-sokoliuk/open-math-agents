import OMAReductions.R_wp_filling_area_conjecture_R2
import Mathlib

/-!
# Finite parity potentials for the relative filling bound

For arbitrary directed extended costs, erasing repetitions preserves an
odd closed walk of no greater cost. Loops are simple cycles of length one.
It therefore suffices to test odd finite vertex sets. On each, a pair of
bounded labels separates the two copies of a basepoint in the parity lift.
Labels can be constructed from path infima without assuming finite distances
or existence of shortest paths.
-/
-- Credit: @ihor-sokoliuk

open MeasureTheory OMA.S_wp_filling_area_conjecture Finset
open scoped ENNReal

namespace OMA.R_wp_filling_area_conjecture_R2_H2_R1

/-- Geometric input. At any finite separation certified on every finite odd
boundary configuration, the area controls the square of that separation. -/
def H1 : Prop :=
  ∀ (N : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))),
    IsCompact M → IsSurfaceWithBoundary M → IsOrientable M →
    IsConnected (boundary M) →
    ∀ A : ↥(boundary M) ≃ₜ ↥(boundary M), Function.Involutive A →
      (∀ x, A x ≠ x) →
      (∀ x y, intrinsicDist (boundary M) (A x) (A y) = intrinsicDist (boundary M) x y) →
      let B := ↥(boundary M)
      let c := fun x y : B => intrinsicDist M x (A y)
      ∀ r : ℝ≥0∞, r < ∞ →
      (∀ S : Finset B, Odd S.card → ∀ b : ↥S, ∃ f g : ↥S → ℝ≥0∞,
        f b = 0 ∧ g b = r ∧
        (∀ x, f x ≤ r ∧ g x ≤ r) ∧
        ∀ x y, g y ≤ f x + c x y ∧ f y ≤ g x + c x y) →
      r ^ 2 ≤ ENNReal.ofReal (Real.pi / 2) * (ENNReal.ofReal (Real.pi / 4) * μH[2] M)

/-- Remove a repeated vertex while keeping an odd closed walk,
using only vertices of the original walk. -/
def H2 : Prop :=
  ∀ (B : Type) (c : B → B → ℝ≥0∞) (n : ℕ) (x : ℕ → B),
    Odd n → x n = x 0 → ¬ Set.InjOn x (↑(range n) : Set ℕ) →
    ∃ (m : ℕ) (y : ℕ → B), m < n ∧ Odd m ∧ y m = y 0 ∧
      (∀ i < m, ∃ j < n, y i = x j) ∧
      (∑ i ∈ range m, c (y i) (y (i + 1))) ≤ ∑ i ∈ range n, c (x i) (x (i + 1))

/-- An odd simple cycle exists on the same vertex support or a subset of it. -/
theorem shorten (cut : H2) {B : Type} (c : B → B → ℝ≥0∞) (n : ℕ) (x : ℕ → B)
    (hn : Odd n) (hx : x n = x 0) :
    ∃ (m : ℕ) (y : ℕ → B), m ≤ n ∧ Odd m ∧ y m = y 0 ∧
      Set.InjOn y (↑(range m) : Set ℕ) ∧ (∀ i < m, ∃ j < n, y i = x j) ∧
      (∑ i ∈ range m, c (y i) (y (i + 1))) ≤ ∑ i ∈ range n, c (x i) (x (i + 1)) := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hs : Set.InjOn x (↑(range n) : Set ℕ)
    · exact ⟨n, x, le_rfl, hn, hx, hs, fun i hi => ⟨i, hi, rfl⟩, le_rfl⟩
    obtain ⟨m, y, hmn, hm, hy, sub, cost⟩ := cut B c n x hn hx hs
    obtain ⟨k, z, hkm, hk, hz, hsinj, sub', cost'⟩ := ih m hmn y hm hy
    refine ⟨k, z, hkm.trans hmn.le, hk, hz, hsinj, ?_, cost'.trans cost⟩
    intro i hi
    obtain ⟨j, hj, he⟩ := sub' i hi
    obtain ⟨l, hl, he'⟩ := sub j hj
    exact ⟨l, hl, he.trans he'⟩

/-- The number of distinct vertices bounds the necessary length. -/
theorem finite_length (cut : H2) {B : Type} (c : B → B → ℝ≥0∞) (n : ℕ) (x : ℕ → B)
    (hn : Odd n) (hx : x n = x 0) (S : Finset B) (hS : ∀ i < n, x i ∈ S) :
    ∃ (m : ℕ) (y : ℕ → B), m ≤ S.card ∧ Odd m ∧ y m = y 0 ∧
      Set.InjOn y (↑(range m) : Set ℕ) ∧ (∀ i < m, y i ∈ S) ∧
      (∑ i ∈ range m, c (y i) (y (i + 1))) ≤ ∑ i ∈ range n, c (x i) (x (i + 1)) := by
  obtain ⟨m, y, _, hm, hy, inj, sub, cost⟩ := shorten cut c n x hn hx
  have inside (i : ℕ) (hi : i < m) : y i ∈ S := by
    obtain ⟨j, hj, e⟩ := sub i hi
    exact e.symm ▸ hS j hj
  refine ⟨m, y, ?_, hm, hy, inj, inside, cost⟩
  simpa only [card_range] using
    card_le_card_of_injOn y (show Set.MapsTo y (↑(range m)) (↑S) from
      fun i hi => inside i (mem_range.mp hi)) inj

theorem same_infimum (cut : H2) {B : Type} (c : B → B → ℝ≥0∞) :
    sInf {s : ℝ≥0∞ | ∃ (n : ℕ) (x : ℕ → B), Odd n ∧ x n = x 0 ∧
      s = ∑ i ∈ range n, c (x i) (x (i + 1))} =
    sInf {s : ℝ≥0∞ | ∃ (n : ℕ) (x : ℕ → B), Odd n ∧ x n = x 0 ∧
      Set.InjOn x (↑(range n) : Set ℕ) ∧ s = ∑ i ∈ range n, c (x i) (x (i + 1))} := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨n, x, hn, hx, _, rfl⟩
    exact sInf_le ⟨n, x, hn, hx, rfl⟩
  · apply le_sInf
    rintro _ ⟨n, x, hn, hx, rfl⟩
    obtain ⟨m, y, _, hm, hy, inj, _, cost⟩ := shorten cut c n x hn hx
    exact le_trans (sInf_le ⟨m, y, hm, hy, inj, rfl⟩) cost

/-- Path infima on the two parity classes furnish bounded labels. No
symmetry, triangle inequality, or finiteness of the costs is needed. -/
theorem labels_of_lower {B : Type} (c : B → B → ℝ≥0∞) (r : ℝ≥0∞)
    (lower : r ≤ sInf {s : ℝ≥0∞ | ∃ (n : ℕ) (x : ℕ → B), Odd n ∧ x n = x 0 ∧
      s = ∑ i ∈ range n, c (x i) (x (i + 1))}) :
    ∀ S : Finset B, Odd S.card → ∀ b : ↥S, ∃ f g : ↥S → ℝ≥0∞,
        f b = 0 ∧ g b = r ∧
        (∀ x, f x ≤ r ∧ g x ≤ r) ∧
        ∀ x y, g y ≤ f x + c x y ∧ f y ≤ g x + c x y := by
  intro S _ b
  let paths := fun (P : ℕ → Prop) (z : B) =>
    {s : ℝ≥0∞ | ∃ (n : ℕ) (x : ℕ → B), P n ∧ x 0 = b.val ∧ x n = z ∧
      s = ∑ i ∈ range n, c (x i) (x (i + 1))}
  let d := fun P z => sInf (paths P z)
  have base : d Even b.val = 0 := by
    apply le_antisymm _ zero_le
    exact sInf_le (show 0 ∈ paths Even b.val from
      ⟨0, fun _ => b.val, ⟨0, rfl⟩, rfl, rfl, by simp⟩)
  have sep : r ≤ d Odd b.val := by
    apply le_sInf
    rintro _ ⟨n, x, hn, start, finish, rfl⟩
    exact lower.trans (sInf_le ⟨n, x, hn, finish.trans start.symm, rfl⟩)
  have edge (P Q : ℕ → Prop) (step : ∀ n, P n → Q (n + 1)) (z w : B) :
      d Q w ≤ d P z + c z w := by
    change sInf (paths Q w) ≤ sInf (paths P z) + c z w
    rw [ENNReal.sInf_add]
    apply le_iInf₂
    rintro _ ⟨n, x, hn, start, finish, rfl⟩
    let y := fun k => if k ≤ n then x k else w
    have agree (k : ℕ) (hk : k ≤ n) : y k = x k := if_pos hk
    have last : y (n + 1) = w := if_neg (by omega)
    refine sInf_le (show _ ∈ paths Q w from
      ⟨n + 1, y, step n hn, (agree 0 (by omega)).trans start, last, ?_⟩)
    rw [sum_range_succ, agree n le_rfl, last, finish]
    congr 1
    refine sum_congr rfl ?_
    intro i hi
    have hi' := mem_range.mp hi
    rw [agree i hi'.le, agree (i + 1) hi']
  have trunc {a b z : ℝ≥0∞} (h : a ≤ b + z) : min r a ≤ min r b + z := by
    rcases le_total r b with h' | h'
    · rw [min_eq_left h']
      exact (min_le_left _ _).trans le_self_add
    · rw [min_eq_right h']
      exact (min_le_right _ _).trans h
  refine ⟨fun x => min r (d Even x.val), fun x => min r (d Odd x.val),
    by simp [base], min_eq_left sep, fun x => ⟨min_le_left _ _, min_le_left _ _⟩, ?_⟩
  intro x y
  exact ⟨trunc (edge Even Odd (fun n hn => Nat.not_even_iff_odd.mp
    (by rw [Nat.even_add_one]; exact not_not.mpr hn)) _ _),
    trunc (edge Odd Even (fun n hn => Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hn)) _ _)⟩

/-- A certificate on the distinct vertices of an odd simple cycle
bounds its cost from below. This includes singleton configurations. -/
theorem lower_of_labels {B : Type} (c : B → B → ℝ≥0∞) (r : ℝ≥0∞)
    (labels : ∀ S : Finset B, Odd S.card → ∀ b : ↥S, ∃ f g : ↥S → ℝ≥0∞,
        f b = 0 ∧ g b = r ∧
        (∀ x, f x ≤ r ∧ g x ≤ r) ∧
        ∀ x y, g y ≤ f x + c x y ∧ f y ≤ g x + c x y) :
    r ≤ sInf {s : ℝ≥0∞ | ∃ (n : ℕ) (x : ℕ → B), Odd n ∧ x n = x 0 ∧
      Set.InjOn x (↑(range n) : Set ℕ) ∧ s = ∑ i ∈ range n, c (x i) (x (i + 1))} := by
  classical
  apply le_sInf
  rintro _ ⟨n, x, hn, hx, inj, rfl⟩
  let S := (range n).image x
  have hcard : S.card = n := (card_image_of_injOn inj).trans (card_range _)
  have mem (i : ℕ) (hi : i ≤ n) : x i ∈ S := by
    rcases lt_or_eq_of_le hi with lt | rfl
    · exact mem_image_of_mem x (mem_range.mpr lt)
    · rw [hx]
      exact mem_image_of_mem x (mem_range.mpr hn.pos)
  let b : ↥S := ⟨x 0, mem 0 (by omega)⟩
  let X := fun i : ℕ => if h : i ≤ n then (⟨x i, mem i h⟩ : ↥S) else b
  have val (i : ℕ) (hi : i ≤ n) : (X i).val = x i := by simp [X, hi]
  have start : X 0 = b := Subtype.ext (val 0 (by omega))
  have finish : X n = b := Subtype.ext ((val n le_rfl).trans hx)
  obtain ⟨f, g, zero, top, _, edge⟩ := labels S (by rwa [hcard]) b
  have walk (k : ℕ) (hk : k ≤ n) :
      (if Even k then f (X k) else g (X k)) ≤
        ∑ i ∈ range k, c (x i) (x (i + 1)) := by
    induction k with
    | zero => simp [start, zero]
    | succ k ih =>
      have prev := ih (by omega)
      have h := edge (X k) (X (k + 1))
      rw [val k (by omega), val (k + 1) hk] at h
      rw [sum_range_succ]
      by_cases he : Even k
      · simp only [if_pos he] at prev
        rw [if_neg (by rw [Nat.even_add_one]; exact not_not.mpr he : ¬ Even (k + 1))]
        exact h.1.trans (add_le_add prev le_rfl)
      · rw [if_neg he] at prev
        rw [if_pos (Nat.even_add_one.mpr he)]
        exact h.2.trans (add_le_add prev le_rfl)
  simpa only [if_neg (Nat.not_even_iff_odd.mpr hn), finish, top] using walk n le_rfl


/-- The two finite tests agree for every threshold. -/
theorem simple_threshold_iff (cut : H2) {B : Type} (c : B → B → ℝ≥0∞) (r : ℝ≥0∞) :
    r ≤ sInf {s : ℝ≥0∞ | ∃ (n : ℕ) (x : ℕ → B), Odd n ∧ x n = x 0 ∧
      Set.InjOn x (↑(range n) : Set ℕ) ∧ s = ∑ i ∈ range n, c (x i) (x (i + 1))} ↔
    ∀ S : Finset B, Odd S.card → ∀ b : ↥S, ∃ f g : ↥S → ℝ≥0∞,
        f b = 0 ∧ g b = r ∧
        (∀ x, f x ≤ r ∧ g x ≤ r) ∧
        ∀ x y, g y ≤ f x + c x y ∧ f y ≤ g x + c x y := by
  refine ⟨fun lower => labels_of_lower c r ?_, lower_of_labels c r⟩
  rwa [same_infimum cut c]

/-- Finite levels detect even an infinite proposed systole. -/
theorem finite_threshold {s C : ℝ≥0∞}
    (h : ∀ r : ℝ≥0∞, r < ∞ → r ≤ s → r ^ 2 ≤ C) : s ^ 2 ≤ C := by
  rcases lt_or_eq_of_le (le_top : s ≤ ∞) with hs | hs
  · exact h s hs le_rfl
  · by_cases hc : C = ∞
    · rw [hc]
      exact le_top
    · have hr : C + 1 < ∞ :=
        ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hc, ENNReal.one_lt_top⟩
      have hle : C + 1 ≤ s := by rw [hs]; exact le_top
      have bad := (le_self_pow₀ (show 1 ≤ C + 1 from le_add_self) (by decide : 2 ≠ 0)).trans
        (h _ hr hle)
      exact False.elim ((ENNReal.lt_add_right hc one_ne_zero).not_ge bad)

/-- The finite test is also necessary. -/
theorem converse (cut : H2) (bound : OMA.R_wp_filling_area_conjecture_R2.H2) : H1 := by
  intro N M hc hs ho hb A hinv hfree hiso B c r _ labels
  have low := lower_of_labels c r labels
  rw [← same_infimum cut c] at low
  exact (pow_le_pow_left₀ zero_le low 2).trans (bound N M hc hs ho hb A hinv hfree hiso)

theorem main : H1 → H2 → OMA.R_wp_filling_area_conjecture_R2.H2 := by
  intro geom cut N M hc hs ho hb A hinv hfree hiso
  let B := ↥(boundary M)
  let c := fun x y : B => intrinsicDist M x (A y)
  change (sInf {s : ℝ≥0∞ | ∃ (n : ℕ) (x : ℕ → B), Odd n ∧ x n = x 0 ∧
      s = ∑ i ∈ range n, c (x i) (x (i + 1))}) ^ 2 ≤ ENNReal.ofReal (Real.pi / 2) * (ENNReal.ofReal (Real.pi / 4) * μH[2] M)
  rw [same_infimum cut c]
  apply finite_threshold
  intro r hr hlow
  apply geom N M hc hs ho hb A hinv hfree hiso r hr
  exact (simple_threshold_iff cut c r).mp hlow

end OMA.R_wp_filling_area_conjecture_R2_H2_R1

