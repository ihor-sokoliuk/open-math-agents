import OMAReductions.R_Erdos779_erdos_779_R1
import Mathlib

/-!
# Short primes following primorials

Credit: @ihor-sokoliuk

We separate an explicit range of new indices from the open tail. For the
finite range the companion certifies primes by the Lucas criterion, using
binary powering with reductions modulo the candidate at every step.
The intervals are strict at both ends, and prime indexing starts at zero.
-/

open Finset Nat

namespace OMA.R_Erdos779_erdos_779_R1_H3_R1

/-- Tail of the sufficient prime estimate. -/
def H1 : Prop :=
  ∀ n : ℕ, 27 ≤ n →
    let P := ∏ i ∈ range (n + 1), nth Nat.Prime i
    ∃ q : ℕ, q.Prime ∧ P + 1 < q ∧ q - P < (nth Nat.Prime (n + 1)) ^ 2

/-- Prime offsets in the lower half of the interval from the twelfth through the twenty-seventh prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n → n ≤ 26 →
    let P := ∏ i ∈ range (n + 1), nth Nat.Prime i
    let y := nth Nat.Prime (n + 1)
    ∃ r : ℕ, r.Prime ∧ y ≤ r ∧ 2 * r < y ^ 2 ∧ (P + r).Prime

theorem main : H1 → H2 → OMA.R_Erdos779_erdos_779_R1.H3 := by
  intro tail verified n hn
  rcases le_or_gt n 26 with h | h
  · obtain ⟨r, hr, _, hsmall, hq⟩ := verified n hn h
    refine ⟨_, hq, Nat.add_lt_add_left hr.one_lt _, ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact lt_of_le_of_lt (by omega : r ≤ 2 * r) hsmall
  · exact tail n h

end OMA.R_Erdos779_erdos_779_R1_H3_R1

