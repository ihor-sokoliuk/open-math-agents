import OMAReductions.R_Erdos852_erdos_852_parts_ii_R2_H2_R2

-- Step Erdos852.erdos_852.parts.ii.R2.H2.R2.H1
-- Credit: @ihor-sokoliuk

/-!
# Quadratic span of a distinct run beyond primeGap 0

A set of h distinct positive even integers costs at least h(h+1) in
total. No averaging or hypothesis on the distribution of primes is needed.
-/

namespace OMA.EvenGapSpan

open Finset

theorem even_sum (s : Finset ℕ) (good : ∀ x ∈ s, 0 < x ∧ x%2 = 0) :
    s.card * (s.card+1) ≤ ∑ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s lt ih =>
    have fresh : a ∉ s := fun ha => (lt a ha).false
    have smaller (x : ℕ) (hx : x ∈ s) := good x (mem_insert_of_mem hx)
    obtain ⟨pa, ea⟩ := good a (mem_insert_self _ _)
    have size : s.card ≤ (Ico 1 (a/2)).card := by
      apply card_le_card_of_injOn (fun x => x/2)
      · intro x hx
        obtain ⟨px, ex⟩ := smaller x hx
        have := lt x hx
        change x/2 ∈ Ico 1 (a/2)
        rw [mem_Ico]
        omega
      · intro x hx y hy eq
        have := (smaller x hx).2
        have := (smaller y hy).2
        change x/2 = y/2 at eq
        omega
    rw [Nat.card_Ico] at size
    rw [sum_insert fresh, card_insert_of_notMem fresh]
    have cost : 2*(s.card+1) ≤ a := by omega
    nlinarith [ih smaller]

theorem gap_good {m : ℕ} (hm : 0 < m) : 0 < primeGap m ∧ primeGap m % 2 = 0 := by
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have odd (k : ℕ) (hk : 0 < k) : Nat.nth Nat.Prime k % 2 = 1 :=
    Nat.odd_iff.mp ((Nat.prime_nth_prime k).odd_of_ne_two (by
      have := Nat.add_two_le_nth_prime k
      omega))
  have step : Nat.nth Nat.Prime m < Nat.nth Nat.Prime (m+1) := mono (Nat.lt_succ_self m)
  have := odd m hm
  have := odd (m+1) (by omega)
  unfold primeGap
  omega

theorem telescope (n H : ℕ) :
    (∑ i ∈ range H, primeGap (n+i)) = Nat.nth Nat.Prime (n+H) - Nat.nth Nat.Prime n := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ, ih, ← Nat.add_assoc]
    have mono : Monotone (Nat.nth Nat.Prime) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
    have := mono (show n ≤ n+H by omega)
    have := mono (show n+H ≤ n+H+1 by omega)
    unfold primeGap
    omega

end OMA.EvenGapSpan

open Finset OMA.EvenGapSpan

theorem OMA.solution : OMA.R_Erdos852_erdos_852_parts_ii_R2_H2_R2.H1 := by
  intro n H hn run
  let g := fun i => primeGap (n+i)
  have inj : Set.InjOn g (range H : Set ℕ) := by
    intro i hi j hj h
    have h₁ := mem_range.mp hi
    have h₂ := mem_range.mp hj
    have eq : n+i = n+j := run ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h
    exact Nat.add_left_cancel eq
  have good : ∀ x ∈ (range H).image g, 0 < x ∧ x%2 = 0 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact gap_good (by omega : 0 < n+i)
  have h := even_sum _ good
  rw [card_image_of_injOn inj, card_range, sum_image inj] at h
  exact h.trans_eq (telescope n H)
