import OMAReductions.R_oeis_a267969_R2_H1_R2

-- Step oeis-a267969.R2.H1.R2.H1
-- Credit: @ihor-sokoliuk

/-!
# Finite greedy potential for over-budget prefixes

Scale cost by L+1 and time by L+2. The integral strict excess in a prefix
of length at most L leaves at least one unit after rescaling. Hence every
maximizer of the positive part of this excess has nonzero length on A.
Dropping the first step gives the required one-step inequality.
-/

open Function Finset

theorem OMA.solution : OMA.R_oeis_a267969_R2_H1_R2.H1 := by
  intro g f A L B bounded bad
  let cost := fun x m => ∑ i ∈ range m, f (g^[i] x)
  let score := fun x m => (L + 1) * cost x m - (L + 2) * m
  have exists_best : ∀ x, ∃ n ≤ L, ∀ m ≤ L, score x m ≤ score x n := by
    intro x
    obtain ⟨n, hn, top⟩ := exists_max_image (range (L+1)) (score x)
      ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
    exact ⟨n, Nat.le_of_lt_succ (mem_range.mp hn),
      fun m hm => top m (mem_range.mpr (Nat.lt_succ_of_le hm))⟩
  choose n hn best using exists_best
  let p := fun x => score x (n x)
  refine ⟨p, ?_, ?_⟩
  · intro x
    have bound : cost x (n x) ≤ L * B := by
      calc
        _ ≤ ∑ _ ∈ range (n x), B := sum_le_sum fun i _ => bounded _
        _ = n x * B := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (hn x)
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ bound)
  intro x hx
  obtain ⟨m, hm, hexcess⟩ := bad x hx
  have hcost : m + 1 ≤ cost x m := hexcess
  have gain : 0 < score x m := by
    apply Nat.sub_pos_of_lt
    exact lt_of_lt_of_le (by nlinarith only [hm]) (Nat.mul_le_mul_left (L + 1) hcost)
  have pos : 0 < score x (n x) := lt_of_lt_of_le gain (best x m hm)
  have nz : n x ≠ 0 := by
    intro h
    simp [h, score, cost] at pos
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have small : r ≤ L := by have := hn x; omega
  rw [hr] at pos
  have balance : score x (r + 1) + (L + 2) * (r + 1) = (L + 1) * cost x (r + 1) :=
    Nat.sub_add_cancel (Nat.lt_of_sub_pos pos).le
  have peel : cost x (r + 1) = cost (g x) r + f x := by
    simp only [cost, sum_range_succ', iterate_succ_apply, iterate_zero_apply]
  rw [peel, Nat.mul_succ, Nat.mul_add (L + 1)] at balance
  have suffix_bound : (L + 1) * cost (g x) r ≤ p (g x) + (L + 2) * r :=
    Nat.sub_le_iff_le_add.mp (best (g x) r small)
  rw [show p x = score x (r+1) by simp only [p, hr]]
  omega
