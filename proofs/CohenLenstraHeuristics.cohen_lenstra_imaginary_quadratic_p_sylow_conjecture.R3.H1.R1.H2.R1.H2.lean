import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3_H1_R1_H2_R1
import Mathlib

/-!
# Tightness and bounded averages of an unbounded statistic

Finite samples need not be nested. Finitely many exceptions to any
asymptotic tail bound are absorbed by taking a larger cutoff.
-/
-- Credit: @ihor-sokoliuk

open Filter Finset
open scoped Classical

variable {α : Type} {S : ℕ → Finset α} {f : α → ℕ}

private theorem markov {w : ℕ → ℕ} (mono : Monotone w)
    (bound : ∀ X, (∑ d ∈ S X, w (f d)) ≤ 2 * (S X).card)
    {X R : ℕ} (nonempty : (S X).Nonempty) {ε : ℝ} (big : 2 < ε * w R) :
    (((S X).filter fun d => R ≤ f d).card : ℝ) < ε * (S X).card := by
  let T := (S X).filter fun d => R ≤ f d
  have h : T.card * w R ≤ 2 * (S X).card := by
    calc
      T.card * w R = ∑ _ ∈ T, w R := by simp
      _ ≤ ∑ d ∈ T, w (f d) := sum_le_sum fun d hd => mono (mem_filter.mp hd).2
      _ ≤ ∑ d ∈ S X, w (f d) := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ 2 * (S X).card := bound X
  have h' : (T.card : ℝ) * w R ≤ 2 * (S X).card := by exact_mod_cast h
  have hp : 0 < (S X).card := card_pos.mpr nonempty
  have hw : 0 < w R := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero, mul_zero] at big
    norm_num at big
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (w R : ℝ))
  exact h'.trans_lt (by
    rw [mul_right_comm ε]
    exact mul_lt_mul_of_pos_right big (by exact_mod_cast hp))

private theorem uniform_cutoff
    (tail : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ᶠ X in atTop,
      (((S X).filter fun d => R ≤ f d).card : ℝ) < ε * (S X).card) (j : ℕ) :
    ∃ R : ℕ, j < R ∧ ∀ X : ℕ, (((S X).filter fun d => R ≤ f d).card : ℝ) ≤
      (1 / 2 : ℝ)^j * (S X).card := by
  obtain ⟨R, hR⟩ := tail ((1 / 2 : ℝ)^j) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hR R le_rfl)
  let L := (range N).sup fun X => (S X).sup f
  let M := max R (max j L + 1)
  refine ⟨M, by unfold M; omega, ?_⟩
  intro X
  by_cases h : N ≤ X
  · refine le_trans ?_ (hN X h).le
    apply Nat.cast_le.mpr
    apply card_le_card
    intro d hd
    obtain ⟨hd, hg⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hd, (le_max_left _ _).trans hg⟩
  · have zero : (S X).filter (fun d => M ≤ f d) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro d hd
      obtain ⟨hd, hg⟩ := mem_filter.mp hd
      have top : f d ≤ L :=
        le_sup_of_le (mem_range.mpr (lt_of_not_ge h)) (le_sup hd)
      unfold M at hg
      omega
    rw [zero, card_empty, Nat.cast_zero]
    positivity

private theorem layers (S : ℕ → Finset α) (f : α → ℕ) (L : ℕ → ℕ)
    (later : ∀ j, j < L j)
    (tail : ∀ j X, (((S X).filter fun d => L j ≤ f d).card : ℝ) ≤
      (1 / 2 : ℝ)^j * (S X).card) :
    ∃ w : ℕ → ℕ, Monotone w ∧ (∀ k : ℕ, ∃ r, k ≤ w r) ∧
      ∀ X : ℕ, (∑ d ∈ S X, w (f d)) ≤ 2 * (S X).card := by
  let w (r : ℕ) := ((range r).filter fun j => L j ≤ r).card
  refine ⟨w, ?_, ?_, ?_⟩
  · intro r s h
    apply card_le_card
    intro j hj
    obtain ⟨hj, hl⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hj).trans_le h), hl.trans h⟩
  · intro k
    let r := (range k).sup L
    refine ⟨r, ?_⟩
    have sub : range k ⊆ (range r).filter fun j => L j ≤ r := by
      intro j hj
      have h : L j ≤ r := le_sup hj
      exact mem_filter.mpr ⟨mem_range.mpr ((later j).trans_le h), h⟩
    exact (card_range k).symm.trans_le (card_le_card sub)
  · intro X
    let M := (S X).sup f
    have row (d : α) (hd : d ∈ S X) :
        (w (f d) : ℝ) = ∑ j ∈ range M, if L j ≤ f d then (1 : ℝ) else 0 := by
      have h : f d ≤ M := le_sup hd
      have eq : (range (f d)).filter (fun j => L j ≤ f d) =
          (range M).filter (fun j => L j ≤ f d) := by
        ext j
        simp only [mem_filter, mem_range]
        have := later j
        omega
      unfold w
      rw [eq, sum_boole]
    have real : (∑ d ∈ S X, (w (f d) : ℝ)) ≤ 2 * (S X).card := by
      calc
        _ = ∑ d ∈ S X, ∑ j ∈ range M, if L j ≤ f d then (1 : ℝ) else 0 :=
          sum_congr rfl row
        _ = ∑ j ∈ range M, (((S X).filter fun d => L j ≤ f d).card : ℝ) := by
          rw [sum_comm]
          simp only [sum_boole]
        _ ≤ ∑ j ∈ range M, (1 / 2 : ℝ)^j * (S X).card :=
          sum_le_sum fun j _ => tail j X
        _ ≤ 2 * (S X).card := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_geometric_two_le M) (by positivity)
    exact_mod_cast real

theorem OMA.solution : OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3_H1_R1_H2_R1.H2 := by
  intro α S f inhabited
  constructor
  · rintro ⟨w, mono, unbounded, bound⟩ ε he
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
    obtain ⟨R₀, h₀⟩ := unbounded k
    refine ⟨R₀, ?_⟩
    intro R hR
    have big : 2 < ε * w R := by
      rw [mul_comm]
      exact (div_lt_iff₀ he).mp (hk.trans_le (by exact_mod_cast h₀.trans (mono hR)))
    filter_upwards [inhabited] with X hX
    exact markov mono bound hX big
  · intro tail
    choose L later small using uniform_cutoff tail
    exact layers S f L later small

