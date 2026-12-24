import OMAReductions.R_Erdos942_erdos_942_R2

/-!
# Counting powerful numbers by jumps of integer square roots

For a positive n and squarefree b there is at most one a with a²b³
between the consecutive squares, including the left endpoint. Thus
the count is precisely the number of bases for which the largest
admissible multiplier increases. All endpoint tests use integer arithmetic.
-/
-- Credit: @ihor-sokoliuk

open Erdos942 Finset

namespace OMA.R_Erdos942_erdos_942_R2_H2_R1

/-- Open estimates on squarefree bases. A single exponent serves both
estimates and all error parameters. -/
def H1 : Prop :=
  let J := fun n b : ℕ => Nat.sqrt ((n ^ 2 - 1) / b ^ 3)
  let B := fun n : ℕ => ((Icc 1 n).filter fun b => Squarefree b ∧ J n b < J (n + 1) b).card
  ∃ c > (0 : ℝ), ∀ k : ℕ,
    (∀ᶠ n in Filter.atTop,
      (B n : ℝ) < (Real.log n) ^ (c + 1 / ((k : ℝ) + 1))) ∧
    {n : ℕ | (B n : ℝ) > (Real.log n) ^ (c - 1 / ((k : ℝ) + 1))}.Infinite

/-- Uniqueness of the squarefree cubic base of a positive powerful number. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → Nat.Powerful m →
    ∃! b : ℕ, Squarefree b ∧ ∃ a : ℕ, m = a ^ 2 * b ^ 3

theorem powerful_product (a b : ℕ) : Nat.Powerful (a ^ 2 * b ^ 3) := by
  intro p hp
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  rcases hp.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2) _
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2).trans
      (pow_dvd_pow b (by decide : 2 ≤ 3))) _

theorem floor_test {n b a : ℕ} (hn : 0 < n) (hb : 0 < b) :
    a ≤ Nat.sqrt ((n ^ 2 - 1) / b ^ 3) ↔ a ^ 2 * b ^ 3 < n ^ 2 := by
  rw [Nat.le_sqrt', Nat.le_div_iff_mul_le (pow_pos hb 3)]
  have := pow_pos hn 2
  omega

theorem step_bound {n b a : ℕ} (hb : 0 < b) (ha : n ^ 2 ≤ a ^ 2 * b ^ 3) :
    (n + 1) ^ 2 ≤ (a + 1) ^ 2 * b ^ 3 := by
  have hb3 : 1 ≤ b ^ 3 := pow_pos hb 3
  have hn : n ≤ a * b ^ 3 := by
    have hs : n ^ 2 ≤ (a * b ^ 3) ^ 2 := by
      rw [mul_pow]
      exact ha.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hs
  nlinarith

theorem unique_multiplier {n b a : ℕ} (hb : 0 < b)
    (hl : n ^ 2 ≤ a ^ 2 * b ^ 3) (hu : a ^ 2 * b ^ 3 < (n + 1) ^ 2) :
    Nat.sqrt (((n + 1) ^ 2 - 1) / b ^ 3) = a := by
  apply le_antisymm _ ((floor_test (Nat.succ_pos n) hb).mpr hu)
  exact Nat.le_of_lt_succ (lt_of_not_ge fun h =>
    (step_bound hb hl).not_gt ((floor_test (Nat.succ_pos n) hb).mp h))

/-- The map sends a successful base b to the value at the upper floor. -/
theorem exact_count (h2 : H2) (n : ℕ) (hn : 0 < n) :
    let J := fun x b : ℕ => Nat.sqrt ((x ^ 2 - 1) / b ^ 3)
    erdos_942.h n = ((Icc 1 n).filter fun b => Squarefree b ∧ J n b < J (n + 1) b).card := by
  intro J
  let s := (Icc 1 n).filter fun b => Squarefree b ∧ J n b < J (n + 1) b
  let f := fun b => J (n + 1) b ^ 2 * b ^ 3
  have good (b : ℕ) (hb : b ∈ s) :
      f b ∈ (Ico (n ^ 2) ((n + 1) ^ 2)).filter Nat.Powerful := by
    obtain ⟨hr, _, hj⟩ := mem_filter.mp hb
    have hb1 : 0 < b := (mem_Icc.mp hr).1
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, powerful_product _ _⟩
    · exact le_of_not_gt (fun h => hj.not_ge ((floor_test hn hb1).mpr h))
    · exact (floor_test (Nat.succ_pos n) hb1).mp le_rfl
  unfold erdos_942.h
  symm
  refine card_bij (fun b _ => f b) good ?_ ?_
  · intro b hb c hc he
    have hm := mem_filter.mp (good b hb)
    have hpos : 0 < f b := (pow_pos hn 2).trans_le (mem_Ico.mp hm.1).1
    apply (h2 (f b) hpos hm.2).unique
    · exact ⟨(mem_filter.mp hb).2.1, J (n + 1) b, rfl⟩
    · exact ⟨(mem_filter.mp hc).2.1, J (n + 1) c, he⟩
  · intro m hm
    obtain ⟨hr, hp⟩ := mem_filter.mp hm
    obtain ⟨hl, hu⟩ := mem_Ico.mp hr
    have hm0 := (pow_pos hn 2).trans_le hl
    obtain ⟨b, ⟨hb, a, he⟩, _⟩ := h2 m hm0 hp
    have hb1 := Nat.pos_of_ne_zero hb.ne_zero
    have hbm : b ^ 3 ≤ m := Nat.le_of_dvd hm0 (he ▸ dvd_mul_left _ _)
    have hb2 : b ≤ n := by
      have hsq := (Nat.pow_le_pow_right hb1 (by decide : 2 ≤ 3)).trans hbm
      exact Nat.le_of_lt_succ (lt_of_not_ge (fun h =>
        hu.not_ge ((Nat.pow_le_pow_left h 2).trans hsq)))
    rw [he] at hl hu
    have hj : J (n + 1) b = a := unique_multiplier hb1 hl hu
    refine ⟨b, mem_filter.mpr ⟨mem_Icc.mpr ⟨hb1, hb2⟩, hb, ?_⟩, ?_⟩
    · rw [hj]
      exact lt_of_not_ge (fun h => hl.not_gt ((floor_test hn hb1).mp h))
    · dsimp only [f]
      rw [hj, he]

theorem main : H1 → H2 → OMA.R_Erdos942_erdos_942_R2.H2 := by
  rintro ⟨c, hc, h⟩ h2
  refine ⟨c, hc, fun k => ⟨?_, ?_⟩⟩
  · filter_upwards [(h k).1, Filter.eventually_gt_atTop (0 : ℕ)] with n hu hn
    rwa [exact_count h2 n hn]
  · apply ((h k).2.sdiff (Set.finite_singleton 0)).mono
    intro n hn
    have hpos := Nat.pos_of_ne_zero (show n ≠ 0 from hn.2)
    simp only [Set.mem_ofPred_eq, exact_count h2 n hpos]
    exact hn.1

theorem converse (h : OMA.R_Erdos942_erdos_942_R2.H2) (h2 : H2) : H1 := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun k => ⟨?_, ?_⟩⟩
  · filter_upwards [(h k).1, Filter.eventually_gt_atTop (0 : ℕ)] with n hu hn
    rwa [exact_count h2 n hn] at hu
  · apply ((h k).2.sdiff (Set.finite_singleton 0)).mono
    intro n hn
    have hpos := Nat.pos_of_ne_zero (show n ≠ 0 from hn.2)
    have hl := hn.1
    simp only [Set.mem_ofPred_eq, exact_count h2 n hpos] at hl
    exact hl

end OMA.R_Erdos942_erdos_942_R2_H2_R1

