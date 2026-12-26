import OMAReductions.R_oeis_a380414_R1_H1_R1_H2_R1

-- Credit: @ihor-sokoliuk
/-!
# The two totient steps in A380414

Three distinct odd prime divisors cost at least 2 · 4 · 6 = 48 in the totient.
Below this threshold the sharp ratio bounds are 15/8 on odd arguments and
15/4 on all arguments, attained at 15 and 30 respectively.
-/

namespace OMA.R_oeis_a380414_R1_H1_R1_H2_R1

open Finset

/-- On odd prime support, a small product of decremented primes bounds
the ratio by its value at the pair 3, 5. -/
theorem support_ratio (s : Finset ℕ)
    (hs : ∀ p ∈ s, 3 ≤ p ∧ p % 2 = 1)
    (h : (∏ p ∈ s, (p - 1)) < 48) :
    8 * (∏ p ∈ s, p) ≤ 15 * ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert p t hp _ =>
    have hpt : p ∉ t := fun hmem => (lt_irrefl p) (hp p hmem)
    have fp := hs p (mem_insert_self _ _)
    rw [prod_insert hpt] at h
    rw [prod_insert hpt, prod_insert hpt]
    induction t using Finset.induction_on_min with
    | empty => simp only [prod_empty, mul_one]; omega
    | insert q u hq _ =>
      have hqu : q ∉ u := fun hmem => (lt_irrefl q) (hq q hmem)
      have fq := hs q (mem_insert_of_mem (mem_insert_self _ _))
      have hpq := hp q (mem_insert_self _ _)
      have hq5 : 5 ≤ q := by omega
      rw [prod_insert hqu] at h
      rw [prod_insert hqu, prod_insert hqu]
      have hu : u = ∅ := by
        by_contra hu
        obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hu
        have fr := hs r (mem_insert_of_mem (mem_insert_of_mem hr))
        have hqr := hq r hr
        have hl : 6 ≤ ∏ i ∈ u, (i - 1) := by
          have sub : {r} ⊆ u := singleton_subset_iff.mpr hr
          refine le_trans (b := ∏ i ∈ ({r} : Finset ℕ), (i - 1)) ?_ ?_
          · rw [prod_singleton]; omega
          · apply prod_le_prod_of_subset_of_one_le sub (by intros; omega)
            intro i hi _
            have := hs i (mem_insert_of_mem (mem_insert_of_mem hi))
            omega
        exact (not_le.mpr h) (show 2 * (4 * 6) ≤ _ from
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hl))
      rw [hu, prod_empty, prod_empty, mul_one, mul_one]
      calc
        _ = (2 * p) * (4 * q) := by ring
        _ ≤ (3 * (p - 1)) * (5 * (q - 1)) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring

/-- No assumption on the size or parity of the input is needed. -/
theorem totient_bound (n : ℕ) (h : Nat.totient n < 48) :
    4 * n ≤ 15 * Nat.totient n ∧ (¬ 2 ∣ n → 8 * n ≤ 15 * Nat.totient n) := by
  by_cases hz : n = 0
  · simp [hz]
  let s := n.primeFactors
  have hl : (∏ p ∈ s, (p - 1)) < 48 := by
    refine lt_of_le_of_lt (Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hz)) ?_) h
    rw [Nat.totient_eq_div_primeFactors_mul n]
    exact dvd_mul_left _ _
  have hs : ∀ p ∈ s.erase 2, 3 ≤ p ∧ p % 2 = 1 := by
    intro p hp
    obtain ⟨hne, hp'⟩ := mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hp'
    exact ⟨by have := hprime.two_le; omega, hprime.eq_two_or_odd.resolve_left hne⟩
  have he : (∏ p ∈ s.erase 2, (p - 1)) = ∏ p ∈ s, (p - 1) := by
    by_cases ht : 2 ∈ s
    · simpa using s.mul_prod_erase (fun i => i - 1) ht
    · rw [erase_eq_of_notMem ht]
  have hout := support_ratio _ hs (he ▸ hl)
  rw [he] at hout
  have scale (k : ℕ) (hk : k * (∏ p ∈ s, p) ≤ 15 * ∏ p ∈ s, (p - 1)) :
      k * n ≤ 15 * Nat.totient n := by
    have ht : Nat.totient n * (∏ p ∈ s, p) = n * ∏ p ∈ s, (p - 1) :=
      Nat.totient_mul_prod_primeFactors n
    have hp : 0 < ∏ p ∈ s, (p - 1) :=
      prod_pos fun i hi => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hi).one_lt
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = Nat.totient n * (k * ∏ p ∈ s, p) := by
        rw [mul_assoc, ← ht]; ring
      _ ≤ Nat.totient n * (15 * ∏ p ∈ s, (p - 1)) := Nat.mul_le_mul_left _ hk
      _ = _ := by ring
  by_cases ht : 2 ∈ s
  · refine ⟨scale 4 ?_, fun hnd => (hnd (Nat.dvd_of_mem_primeFactors ht)).elim⟩
    rw [← s.mul_prod_erase (fun i => i) ht, ← mul_assoc]
    exact hout
  · rw [erase_eq_of_notMem ht] at hout
    have ho := scale 8 hout
    exact ⟨by omega, fun _ => ho⟩

theorem small_first :
    ∀ i : Fin 15, Nat.totient (2 + 2 * i.val) ∈ ({1, 2, 4, 6, 8} : Finset ℕ) ↔
      2 * i.val ≤ 18 ∨ 2 * i.val = 22 ∨ 2 * i.val = 28 := by
  decide +kernel

theorem small_second :
    ∀ i : Fin 25, (Nat.totient (3 + 2 * i.val) ≤ 18 ∨
      Nat.totient (3 + 2 * i.val) = 22 ∨ Nat.totient (3 + 2 * i.val) = 28) ↔
      2 * i.val ≤ 20 ∨ 2 * i.val = 24 ∨ 2 * i.val = 26 := by
  decide +kernel

theorem not_twenty_six (n : ℕ) : Nat.totient n ≠ 26 := by
  intro hn
  have h := (totient_bound n (by omega)).1
  have hf : ∀ i : Fin 98, Nat.totient i.val ≠ 26 := by decide +kernel
  exact hf ⟨n, by omega⟩ hn

/-- All even preimages of the five allowed values after the outer step. -/
theorem first_test (u : ℕ) (hu : Even u) :
    Nat.totient (2 + u) ∈ ({1, 2, 4, 6, 8} : Finset ℕ) ↔
      u ≤ 18 ∨ u = 22 ∨ u = 28 := by
  by_cases hb : u ≤ 28
  · obtain ⟨j, rfl⟩ := hu
    rw [← two_mul]
    exact small_first ⟨j, by omega⟩
  · have he : 8 < Nat.totient (2 + u) := by
      by_contra! h
      have := (totient_bound (2 + u) (by omega)).1
      omega
    simp only [mem_insert, mem_singleton]
    omega

/-- The exceptional preimage 26 is real for this map on even inputs. -/
theorem even_test (v : ℕ) (hv : Even v) :
    Nat.totient (2 + Nat.totient (3 + v)) ∈ ({1, 2, 4, 6, 8} : Finset ℕ) ↔
      v ≤ 20 ∨ v = 24 ∨ v = 26 := by
  rw [first_test _ (Nat.totient_even (by omega))]
  obtain ⟨i, rfl⟩ := hv
  rw [← two_mul]
  by_cases hi : i < 25
  · exact small_second ⟨i, hi⟩
  · have he : 28 < Nat.totient (3 + 2 * i) := by
      by_contra! h
      have := (totient_bound (3 + 2 * i) (by omega)).2 (by omega)
      omega
    omega

end OMA.R_oeis_a380414_R1_H1_R1_H2_R1

open OMA.R_oeis_a380414_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a380414_R1_H1_R1_H2_R1.H1 := by
  intro m
  dsimp only
  by_cases hm : 2 < m
  · have he := Nat.totient_even hm
    rw [even_test _ he]
    have hn := not_twenty_six m
    obtain ⟨i, hi⟩ := he
    omega
  · interval_cases m <;> decide +kernel

