import OMAReductions.R_oeis_a380414_R1_H1_R1

-- Credit: @ihor-sokoliuk
/-!
# Exact range test after stripping the two outer totients

The parent step (H2 of https://github.com/lefttosolve2/open-math-agents/pull/247926)
uses the prime-power fold in https://oeis.org/A380414.
The tail after 2 and 3 is itself a totient, even for the empty fold since φ(0) = 0.
H1 concerns arbitrary such inputs. H2 is the open restriction on the shorter fold.
-/

namespace OMA.R_oeis_a380414_R1_H1_R1_H2_R1

open OMA.S_oeis_a380414

/-- The two outer operations on the whole image of Euler's totient. -/
def H1 : Prop :=
  ∀ m : ℕ,
    let v := Nat.totient m
    Nat.totient (2 + Nat.totient (3 + v)) ∈ ({1, 2, 4, 6, 8} : Finset ℕ) ↔
      v ≤ 24 ∧ v ≠ 22

/-- The residual fold starts at the prime power 4 when nonempty. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let v := S_oeis_a380414.inner n (n - 2)
    v ≤ 24 ∧ v ≠ 22

theorem first_terms : q 0 = 2 ∧ q 1 = 3 := by
  have c2 : Nat.count IsPrimePow 2 = 0 := by decide +kernel
  have c3 : Nat.count IsPrimePow 3 = 1 := by decide +kernel
  exact ⟨c2 ▸ Nat.nth_count Nat.prime_two.isPrimePow,
    c3 ▸ Nat.nth_count Nat.prime_three.isPrimePow⟩

theorem inner_is_totient (n j : ℕ) :
    ∃ m : ℕ, S_oeis_a380414.inner n j = Nat.totient m := by
  cases j with
  | zero => exact ⟨0, Nat.totient_zero.symm⟩
  | succ j => exact ⟨q (n - (j + 1)) + S_oeis_a380414.inner n j, rfl⟩

theorem unfold_two {n : ℕ} (hn : 2 ≤ n) :
    a n = Nat.totient (2 + Nat.totient (3 + S_oeis_a380414.inner n (n - 2))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change S_oeis_a380414.inner (m + 2) (m + 2) = _
  rw [S_oeis_a380414.inner, Nat.sub_self, first_terms.1, S_oeis_a380414.inner, show m + 2 - (m + 1) = 1 by omega,
    first_terms.2, show m + 2 - 2 = m by omega]

theorem pointwise (h : H1) {n : ℕ} (hn : 2 ≤ n) :
    a n ∈ ({1, 2, 4, 6, 8} : Finset ℕ) ↔
      S_oeis_a380414.inner n (n - 2) ≤ 24 ∧ S_oeis_a380414.inner n (n - 2) ≠ 22 := by
  obtain ⟨m, hm⟩ := inner_is_totient n (n - 2)
  rw [unfold_two hn, hm]
  exact h m

theorem criterion (h : H1) : OMA.R_oeis_a380414_R1_H1_R1.H2 ↔ H2 := by
  constructor
  · intro hprev n hn
    exact (pointwise h hn).mp (hprev n (by omega) (by omega))
  · intro htail n hn hne
    have hn' : 2 ≤ n := by omega
    exact (pointwise h hn').mpr (htail n hn')

theorem main : H1 → H2 → OMA.R_oeis_a380414_R1_H1_R1.H2 :=
  fun h => (criterion h).mpr

end OMA.R_oeis_a380414_R1_H1_R1_H2_R1
