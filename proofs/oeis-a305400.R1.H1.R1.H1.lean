import OMAReductions.R_oeis_a305400_R1_H1_R1

-- Step oeis-a305400.R1.H1.R1.H1
-- Credit: @ihor-sokoliuk

/-!
# Comparing a sorted set of primes with the initial segment

The definition of Nat.nth as a least element directly gives the comparison
at rank i once the smaller ranks have been compared. Multiplying the
pointwise inequalities also covers the empty set.
-/

open OMA.S_oeis_a305400 Finset

theorem OMA.solution : OMA.R_oeis_a305400_R1_H1_R1.H1 := by
  intro s prime
  let e : Fin s.card ↪o ℕ := s.orderEmbOfFin rfl
  have lower : ∀ i : ℕ, ∀ hi : i < s.card, Nat.nth Nat.Prime i ≤ e ⟨i, hi⟩ := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      rw [Nat.nth_eq_sInf]
      apply Nat.sInf_le
      refine ⟨prime _ (s.orderEmbOfFin_mem rfl ⟨i, hi⟩), ?_⟩
      intro j hj
      exact (ih j hj (hj.trans hi)).trans_lt (e.strictMono (show (⟨j, hj.trans hi⟩ : Fin s.card) <
        ⟨i, hi⟩ from hj))
  calc
    primorialSeq s.card = ∏ i : Fin s.card, Nat.nth Nat.Prime i.val :=
      (Fin.prod_univ_eq_prod_range (Nat.nth Nat.Prime) s.card).symm
    _ ≤ ∏ i : Fin s.card, e i := prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => lower i i.isLt
    _ = ∏ p ∈ s, p := by
      have h := prod_map univ e.toEmbedding (fun q => q)
      rw [show univ.map e.toEmbedding = s from s.map_orderEmbOfFin_univ rfl] at h
      exact h.symm
