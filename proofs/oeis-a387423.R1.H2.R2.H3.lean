import OMAReductions.R_oeis_a387423_R1_H2_R2

/-!
# A cubic abundancy estimate for odd integers

Credit: @ihor-sokoliuk

The map p ↦ (p−1)/3 on odd primes is injective. Hence the largest
of m+1 such primes is at least 3m+1. For m ≥ 2 the cube of its
Euler factor is at most (3m+2)/(3m−1), which telescopes.
-/

namespace CubicBound

open Finset ArithmeticFunction

lemma residue {p : ℕ} (hp : p.Prime) (op : Odd p) :
    p % 2 = 1 ∧ (p = 3 ∨ p%3 ≠ 0) ∧ 3 ≤ p := by
  have o := Nat.odd_iff.mp op
  have h := hp.two_le
  refine ⟨o,?_,by omega⟩
  by_cases e : p%3 = 0
  · exact Or.inl ((hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero e)).resolve_left
      (by decide)).symm
  · exact Or.inr e

lemma spacing {s : Finset ℕ} {p : ℕ} (good : ∀ q ∈ s, Nat.Prime q ∧ Odd q)
    (top : ∀ q ∈ s, q ≤ p) : 3*s.card ≤ p+2 := by
  have card : s.card ≤ (range ((p-1)/3 + 1)).card := by
    refine card_le_card_of_injOn (fun q => (q-1)/3) ?_ ?_
    · intro q hq
      have := top q hq
      apply mem_range.mpr
      change (q-1)/3 < (p-1)/3 + 1
      omega
    · intro q hq r hr same
      obtain ⟨a,b,c⟩ := residue (good q hq).1 (good q hq).2
      obtain ⟨d,e,f⟩ := residue (good r hr).1 (good r hr).2
      change (q-1)/3 = (r-1)/3 at same
      have aq := Nat.mod_add_div (q-1) 3
      have ar := Nat.mod_add_div (r-1) 3
      have cq : q = 3 ∨ (q-1)%3 ≤ 1 := by omega
      have cr : r = 3 ∨ (r-1)%3 ≤ 1 := by omega
      omega
  rw [card_range] at card
  by_cases h : s.Nonempty
  · obtain ⟨q,hq⟩ := h
    have := top q hq
    have := (good q hq).1.two_le
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

lemma telescope {m p : ℕ} (hm : 2 ≤ m) (bound : 3*m+1 ≤ p) :
    (12*m-4)*p^3 ≤ (12*(m+1)-4)*(p-1)^3 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le bound
  rw [show 3*m+1+x-1 = 3*m+x by omega,
    show 12*(m+1)-4 = 12*m+8 by omega]
  have t := congrArg (fun z => z * (3*m+1+x)^3)
    (Nat.sub_add_cancel (show 4 ≤ 12*m by omega))
  change (12*m-4+4)*(3*m+1+x)^3 = 12*m*(3*m+1+x)^3 at t
  rw [add_mul] at t
  linarith only [t, Nat.zero_le x, Nat.zero_le m, Nat.zero_le (m^2*x),
    Nat.zero_le (m*x^2), Nat.zero_le (m*x), Nat.zero_le (x^2), Nat.zero_le (x^3)]

lemma pair {p q : ℕ} (hp : 5 ≤ p) (hq : 3 ≤ q) :
    3*(p*q)^3 ≤ 20*((p-1)*(q-1))^3 := by
  have a : 4*p ≤ 5*(p-1) := by omega
  have b : 2*q ≤ 3*(q-1) := by omega
  have h := Nat.pow_le_pow_left (Nat.mul_le_mul a b) 3
  linarith only [h, Nat.zero_le (((p-1)*(q-1))^3)]

lemma cubic {s : Finset ℕ} (good : ∀ p ∈ s, Nat.Prime p ∧ Odd p) (many : 2 ≤ s.card) :
    3*(∏ p ∈ s, p)^3 ≤ (12*s.card-4)*(∏ p ∈ s, (p-1))^3 := by
  induction s using Finset.induction_on_max with
  | empty => simp at many
  | insert p s top ih =>
    have out : p ∉ s := fun h => lt_irrefl p (top p h)
    have gs : ∀ q ∈ s, Nat.Prime q ∧ Odd q := fun q h => good q (mem_insert_of_mem h)
    have bound := spacing good (p := p) (by
      intro q h
      rcases mem_insert.mp h with rfl|h
      · exact le_rfl
      · exact (top q h).le)
    rw [card_insert_of_notMem out] at bound many ⊢
    rw [prod_insert out,prod_insert out]
    by_cases one : s.card = 1
    · have hp := Nat.odd_iff.mp (good p (mem_insert_self _ _)).2
      have five : 5 ≤ p := by omega
      obtain ⟨q,rfl⟩ := card_eq_one.mp one
      have hq := gs q (mem_singleton_self _)
      simpa using pair five (residue hq.1 hq.2).2.2
    · have two : 2 ≤ s.card := by omega
      have old := ih gs two
      have ratio := telescope two (p := p) (by omega)
      have a := Nat.mul_le_mul_left (p^3) old
      have b := Nat.mul_le_mul_right ((∏ q ∈ s, (q-1))^3) ratio
      linarith only [a,b]

lemma euler {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n * (∏ p ∈ n.primeFactors, (p-1)) ≤ n * (∏ p ∈ n.primeFactors, p) := by
  have local_bound (p : ℕ) (mem : p ∈ n.primeFactors) :
      sigma 1 (p^n.factorization p) * (p-1) ≤ p^n.factorization p * p := by
    have hp := Nat.prime_of_mem_primeFactors mem
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_lt.le, pow_succ]
    omega
  have total := Finset.prod_le_prod (fun p _ => Nat.zero_le _) local_bound
  have factor := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod,Nat.support_factorization] at factor
  rw [prod_mul_distrib, prod_mul_distrib, factor] at total
  rw [IsMultiplicative.multiplicative_factorization (sigma 1) isMultiplicative_sigma hn,
    Finsupp.prod,Nat.support_factorization]
  exact total

lemma deduce {s : Finset ℕ} {K : ℕ} (good : ∀ p ∈ s, Nat.Prime p ∧ Odd p)
    (non : s.Nonempty) (le : K * (∏ p ∈ s, (p-1)) ≤ ∏ p ∈ s, p) :
    K^3 < 4*s.card := by
  by_cases one : s.card = 1
  · obtain ⟨p,rfl⟩ := card_eq_one.mp one
    have g := good p (mem_singleton_self _)
    have three := (residue g.1 g.2).2.2
    simp only [prod_singleton] at le
    have small : K ≤ 1 := by
      by_contra! bad
      have := Nat.mul_le_mul_right (p-1) (show 2 ≤ K by omega)
      omega
    simpa using lt_of_le_of_lt (Nat.pow_le_pow_left small 3) (by decide : 1^3 < 4*1)
  have pos : 0 < (∏ p ∈ s, (p-1))^3 := Nat.pow_pos (Finset.prod_pos fun p m =>
    Nat.sub_pos_of_lt (good p m).1.one_lt)
  have many : 2 ≤ s.card := by have := Finset.card_pos.mpr non; omega
  have bd := cubic good many
  have x := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left le 3)
  rw [mul_pow,← mul_assoc] at x
  have y := Nat.le_of_mul_le_mul_right (x.trans bd) pos
  omega

end CubicBound

open ArithmeticFunction Finset in
theorem OMA.solution : OMA.R_oeis_a387423_R1_H2_R2.H3 := by
  intro n K hn odd h
  have nz : n ≠ 0 := by omega
  have upper := CubicBound.euler nz
  have lower := Nat.mul_le_mul_right (∏ p ∈ n.primeFactors, (p-1)) h
  rw [mul_comm K n,mul_assoc] at lower
  have le := Nat.le_of_mul_le_mul_left (lower.trans upper) (show 0 < n by omega)
  exact CubicBound.deduce (fun p m => ⟨Nat.prime_of_mem_primeFactors m,
    odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors m)⟩) (Nat.nonempty_primeFactors.mpr hn) le

