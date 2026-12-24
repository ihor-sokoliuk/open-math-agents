import OMAReductions.R_OeisA92243_conjecture3_R1

-- Credit: @ihor-sokoliuk

/-! # Removing all threshold crossings in the prime-gap score -/

open Finset OeisA92243

namespace OMA.R_OeisA92243_conjecture3_R1_H2_R2

/-- The net contribution of crossings of any threshold is an endpoint difference. -/
def H1 : Prop :=
  ∀ (g : ℕ → ℕ) (T m n : ℕ), m ≤ n →
    (∑ k ∈ Icc (m + 1) n, ((g k : ℤ) - g (k - 1)).sign) =
      (∑ k ∈ Icc (m + 1) n, if g (k - 1) ≤ T ∧ g k ≤ T then
        ((g k : ℤ) - g (k - 1)).sign else 0) +
      (∑ k ∈ Icc (m + 1) n, if T < g (k - 1) ∧ T < g k then
        ((g k : ℤ) - g (k - 1)).sign else 0) +
      (if T < g n then 1 else 0) - (if T < g m then 1 else 0)

/-- Bound only the excess of internal rises over internal falls, and only at
stages that are themselves internal rises. Both gaps must be at least four. -/
def H2 : Prop :=
  ∃ C : ℤ, ∀ n : ℕ, 1000000 < n → 4 ≤ OeisA92243.primeGap (n - 1) → OeisA92243.primeGap (n - 1) < OeisA92243.primeGap n →
    (((Icc 3 n).filter fun k => 4 ≤ OeisA92243.primeGap (k - 1) ∧
          OeisA92243.primeGap (k - 1) < OeisA92243.primeGap k).card : ℤ) -
        (((Icc 3 n).filter fun k => 4 ≤ OeisA92243.primeGap k ∧
          OeisA92243.primeGap k < OeisA92243.primeGap (k - 1)).card : ℤ) ≤ C

lemma initial_gaps : OeisA92243.primeGap 1 = 1 ∧ OeisA92243.primeGap 2 = 2 := by
  simp [OeisA92243.primeGap]

lemma gap_cases {n : ℕ} (hn : 2 ≤ n) : OeisA92243.primeGap n = 2 ∨ 4 ≤ OeisA92243.primeGap n := by
  have mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hprev := mono.monotone (show 1 ≤ n - 1 by omega)
  rw [Nat.nth_prime_one_eq_three] at hprev
  have hlt := mono (show n - 1 < n by omega)
  obtain ⟨a, ha⟩ := (Nat.prime_nth_prime (n - 1)).odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := (Nat.prime_nth_prime n).odd_of_ne_two (by omega)
  unfold OeisA92243.primeGap
  omega

lemma three_not_dvd {n : ℕ} (hn : 2 ≤ n) : ¬ 3 ∣ Nat.nth Nat.Prime n := by
  have h : Nat.nth Nat.Prime 2 ≤ Nat.nth Nat.Prime n :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hn
  rw [Nat.nth_prime_two_eq_five] at h
  intro hd
  have := (Nat.dvd_prime (Nat.prime_nth_prime n)).mp hd
  omega

/-- Above 3, one of three numbers spaced by two would be divisible by three. -/
lemma after_two {n : ℕ} (hn : 3 ≤ n) (h : OeisA92243.primeGap n = 2) : 4 ≤ OeisA92243.primeGap (n + 1) := by
  rcases gap_cases (show 2 ≤ n + 1 by omega) with h' | h'
  · have ha := three_not_dvd (show 2 ≤ n - 1 by omega)
    have hb := three_not_dvd (show 2 ≤ n by omega)
    have hc := three_not_dvd (show 2 ≤ n + 1 by omega)
    unfold OeisA92243.primeGap at h h'
    rw [Nat.add_sub_cancel] at h'
    omega
  · exact h'

lemma cast_count (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((s.filter P).card : ℤ) = ∑ k ∈ s, if P k then (1 : ℤ) else 0 := by
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : P i <;> simp [h]

lemma internal_step {x y : ℕ} (hx : x = 2 ∨ 4 ≤ x) (hy : y = 2 ∨ 4 ≤ y) :
    (if 2 < x ∧ 2 < y then ((y : ℤ) - x).sign else 0) =
      (if 4 ≤ x ∧ x < y then 1 else 0) - (if 4 ≤ y ∧ y < x then 1 else 0) := by
  rcases lt_trichotomy x y with h | h | h
  · rw [Int.sign_eq_one_of_pos (by omega)]
    split_ifs <;> omega
  · subst y
    simp
  · rw [Int.sign_eq_neg_one_of_neg (by omega)]
    split_ifs <;> omega

/-- An exact identity starting at the third comparison index. The first
comparison contributes one. All later low-low comparisons are ties. -/
lemma score_eq (cross : H1) (n : ℕ) (hn : 2 ≤ n) :
    a n = ((((Icc 3 n).filter fun k => 4 ≤ OeisA92243.primeGap (k - 1) ∧
          OeisA92243.primeGap (k - 1) < OeisA92243.primeGap k).card : ℤ) -
        (((Icc 3 n).filter fun k => 4 ≤ OeisA92243.primeGap k ∧
          OeisA92243.primeGap k < OeisA92243.primeGap (k - 1)).card : ℤ)) +
      1 + (if 2 < OeisA92243.primeGap n then 1 else 0) := by
  have seteq : Icc 2 n = insert 2 (Icc (2 + 1) n) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  have start : ((OeisA92243.primeGap 2 : ℤ) - OeisA92243.primeGap (2 - 1)).sign = 1 := by
    rw [show (2 : ℕ) - 1 = 1 by rfl, initial_gaps.1, initial_gaps.2]
    decide
  have low : (∑ k ∈ Icc (2 + 1) n, if OeisA92243.primeGap (k - 1) ≤ 2 ∧ OeisA92243.primeGap k ≤ 2 then
      ((OeisA92243.primeGap k : ℤ) - OeisA92243.primeGap (k - 1)).sign else 0) = 0 := by
    apply sum_eq_zero
    intro k hk
    have h := (mem_Icc.mp hk).1
    have hx := gap_cases (show 2 ≤ k - 1 by omega)
    have hy := gap_cases (show 2 ≤ k by omega)
    split
    · rw [show OeisA92243.primeGap k = OeisA92243.primeGap (k - 1) by omega]
      simp
    · rfl
  rw [OeisA92243.a, if_neg (by omega), seteq, sum_insert (by simp), start,
    cross OeisA92243.primeGap 2 2 n hn, low, if_neg (show ¬ 2 < OeisA92243.primeGap 2 by rw [initial_gaps.2]; omega),
    cast_count, cast_count, ← sum_sub_distrib]
  have high : (∑ k ∈ Icc (2 + 1) n, if 2 < OeisA92243.primeGap (k - 1) ∧ 2 < OeisA92243.primeGap k then
      ((OeisA92243.primeGap k : ℤ) - OeisA92243.primeGap (k - 1)).sign else 0) =
      ∑ k ∈ Icc 3 n, ((if 4 ≤ OeisA92243.primeGap (k - 1) ∧ OeisA92243.primeGap (k - 1) < OeisA92243.primeGap k
        then (1 : ℤ) else 0) - (if 4 ≤ OeisA92243.primeGap k ∧ OeisA92243.primeGap k < OeisA92243.primeGap (k - 1)
        then 1 else 0)) := by
    refine sum_congr rfl fun k hk => ?_
    have h := (mem_Icc.mp hk).1
    exact internal_step (gap_cases (by omega)) (gap_cases (by omega))
  rw [high]
  ring

/-- Exact tail ceiling criterion. A last gap of two delays the full two-point
offset by just one stage, during which the internal excess stays fixed. -/
lemma sharp (cross : H1) (N : ℕ) (hN : 3 ≤ N) (B : ℤ) :
    let E : ℕ → ℤ := fun n =>
      (((Icc 3 n).filter fun k => 4 ≤ OeisA92243.primeGap (k - 1) ∧
          OeisA92243.primeGap (k - 1) < OeisA92243.primeGap k).card : ℤ) -
        (((Icc 3 n).filter fun k => 4 ≤ OeisA92243.primeGap k ∧
          OeisA92243.primeGap k < OeisA92243.primeGap (k - 1)).card : ℤ)
    (∀ n : ℕ, N ≤ n → a n ≤ B) ↔
      E N ≤ B - 2 ∧ ∀ n : ℕ, N ≤ n → 4 ≤ OeisA92243.primeGap (n - 1) →
        OeisA92243.primeGap (n - 1) < OeisA92243.primeGap n → E n ≤ B - 2 := by
  intro E
  have update : ∀ n, N ≤ n → E (n + 1) = E n +
      (if 4 ≤ OeisA92243.primeGap n ∧ OeisA92243.primeGap n < OeisA92243.primeGap (n + 1) then 1 else 0) -
      (if 4 ≤ OeisA92243.primeGap (n + 1) ∧ OeisA92243.primeGap (n + 1) < OeisA92243.primeGap n then 1 else 0) := by
    intro n hn
    dsimp only [E]
    have h3 : 3 ≤ n + 1 := by omega
    rw [cast_count, cast_count, cast_count, cast_count,
      sum_Icc_succ_top h3, sum_Icc_succ_top h3, Nat.add_sub_cancel]
    ring
  have eq : ∀ n, N ≤ n → a n = E n + 1 + (if 2 < OeisA92243.primeGap n then 1 else 0) :=
    fun n hn => score_eq cross n (by omega)
  constructor
  · intro bound
    have all : ∀ n, N ≤ n → E n ≤ B - 2 := by
      intro n hn
      rcases gap_cases (show 2 ≤ n by omega) with h | h
      · have next := after_two (show 3 ≤ n by omega) h
        have hu := update n hn
        rw [if_neg (by omega), if_neg (by omega)] at hu
        have le := bound (n + 1) (by omega)
        rw [eq _ (by omega), if_pos (by omega)] at le
        omega
      · have le := bound n hn
        rw [eq _ hn, if_pos (by omega)] at le
        omega
    exact ⟨all N le_rfl, fun n hn _ _ => all n hn⟩
  · rintro ⟨base, rise⟩
    have all : ∀ n, N ≤ n → E n ≤ B - 2 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact base
      | succ n hn ih =>
        by_cases h : 4 ≤ OeisA92243.primeGap n ∧ OeisA92243.primeGap n < OeisA92243.primeGap (n + 1)
        · exact rise (n + 1) (by omega) (by simpa using h.1) (by simpa using h.2)
        · rw [update n hn, if_neg h]
          split <;> omega
    intro n hn
    rw [eq n hn]
    have h := all n hn
    split <;> omega

lemma necessary (cross : H1) (bound : OMA.R_OeisA92243_conjecture3_R1.H2) : H2 := by
  obtain ⟨B, hb⟩ := bound
  obtain ⟨_, rise⟩ := (sharp cross 1000001 (by decide) B).mp (fun n hn => hb n (by omega))
  refine ⟨B - 2, ?_⟩
  intro n hn h4 hlt
  exact rise n (by omega) h4 hlt

theorem main : H1 → H2 → OMA.R_OeisA92243_conjecture3_R1.H2 := by
  intro cross h
  obtain ⟨C, hc⟩ := h
  let E : ℕ → ℤ := fun n =>
    (((Icc 3 n).filter fun k => 4 ≤ OeisA92243.primeGap (k - 1) ∧
          OeisA92243.primeGap (k - 1) < OeisA92243.primeGap k).card : ℤ) -
        (((Icc 3 n).filter fun k => 4 ≤ OeisA92243.primeGap k ∧
          OeisA92243.primeGap k < OeisA92243.primeGap (k - 1)).card : ℤ)
  let B := max C (E 1000001) + 2
  refine ⟨B, ?_⟩
  have hb : ∀ n : ℕ, 1000001 ≤ n → a n ≤ B := by
    apply (sharp cross 1000001 (by decide) B).mpr
    constructor
    · change E 1000001 ≤ max C (E 1000001) + 2 - 2
      omega
    · intro n hn h4 hlt
      exact (hc n (by omega) h4 hlt).trans (show C ≤ max C (E 1000001) + 2 - 2 by omega)
  exact fun n hn => hb n (by omega)

end OMA.R_OeisA92243_conjecture3_R1_H2_R2
