import OMAReductions.R_Erdos236_erdos_236_R2_H2_R2
import Mathlib

/-!
# Expanding the dyadic moment

The conversion from a list filter to a finset filter follows the
argument in Erdos236.erdos_236.R2.H2.R1.
-/
-- Credit: @ihor-sokoliuk

open Finset

private theorem weighted_subsets (B : ℕ) (s : Finset ℕ) :
    (B+1)^s.card = ∑ T ∈ s.powerset, B^T.card := by
  simpa only [prod_const] using (prod_add_one (f := fun _ : ℕ => B) s)

private theorem at_point {L n : ℕ} (B : ℕ) (hn : n ∈ Ico (2^L) (2^(L+1))) :
    (B+1)^Erdos236.f n =
      ∑ S ∈ (range (L+1)).powerset, if ∀ k ∈ S, Nat.Prime (n - 2^k)
        then B^S.card else 0 := by
  have log_eq : Nat.log 2 n = L :=
    Nat.log_eq_of_pow_le_of_lt_pow (mem_Ico.mp hn).1 (mem_Ico.mp hn).2
  let s := (range (L+1)).filter fun k => Nat.Prime (n - 2^k)
  have eq : Erdos236.f n = s.card := by
    unfold Erdos236.f
    rw [Nat.log2_eq_log_two, log_eq, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    apply congrArg Finset.card
    ext k
    simp [s]
  have subsets : s.powerset =
      (range (L+1)).powerset.filter (fun S => ∀ k ∈ S, Nat.Prime (n - 2^k)) := by
    ext S
    rw [mem_powerset, mem_filter, mem_powerset]
    constructor
    · intro sub
      exact ⟨fun k hk => (mem_filter.mp (sub hk)).1, fun k hk => (mem_filter.mp (sub hk)).2⟩
    · rintro ⟨sub, good⟩ k hk
      exact mem_filter.mpr ⟨sub hk, good k hk⟩
  rw [eq, weighted_subsets, subsets, sum_filter]

theorem OMA.solution : OMA.R_Erdos236_erdos_236_R2_H2_R2.H2 := by
  intro B L
  calc
    _ = ∑ n ∈ Ico (2^L) (2^(L+1)), ∑ S ∈ (range (L+1)).powerset,
        if ∀ k ∈ S, Nat.Prime (n - 2^k) then B^S.card else 0 :=
      sum_congr rfl fun _ hn => at_point B hn
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro S hS
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]

