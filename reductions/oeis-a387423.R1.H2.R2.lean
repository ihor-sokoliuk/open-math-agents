import OMAReductions.R_oeis_a387423_R1
import Mathlib

/-!
# A cubic support bound and a valuation formula for odd inputs

Credit: @ihor-sokoliuk

If σ(n) = 2^k n + r with 0 < r < 2^k, the Euler product forces
8^k < 4ω(n). At most v₂(r) < k primes can occur to odd powers.
More precisely an odd exponent a at p contributes v₂(p+1)+v₂(a+1)−1.
For k = 1 every exponent is even. Every prime divisor of every local
divisor sum must then be 1 or 3 modulo 8.
-/

namespace OMA.R_oeis_a387423_R1_H2_R2

open Finset ArithmeticFunction

/-- Quasiperfect case, with the local quadratic residue condition. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → IsSquare n → 3 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, ∀ q : ℕ, q.Prime → q ∣ sigma 1 (p^n.factorization p) →
      q%8 = 1 ∨ q%8 = 3) →
    sigma 1 n ≠ 2*n+1

/-- Larger shifts. The squarefree kernel has at most v₂(r) prime factors
and the total support has more than 8^k / 4 primes. -/
def H2 : Prop :=
  ∀ n k r : ℕ, 2 ≤ n → Odd n → 2 ≤ k → 0 < r → r < 2^k →
    8^k < 4*n.primeFactors.card →
    let A := n.primeFactors.filter fun p => Odd (n.factorization p)
    A.card ≤ padicValNat 2 r → padicValNat 2 r < k →
    (∑ p ∈ A, (padicValNat 2 (p+1) + padicValNat 2 (n.factorization p+1) - 1))
      = padicValNat 2 r →
    sigma 1 n ≠ 2^k*n+r

/-- A cubic lower bound for the number of distinct prime factors of an
odd integer, in terms of any integer below or equal to its abundancy. -/
def H3 : Prop :=
  ∀ n K : ℕ, 2 ≤ n → Odd n → K*n ≤ sigma 1 n → K^3 < 4*n.primeFactors.card

lemma residual_val {k r n : ℕ} (hr : 0 < r) (lt : r < 2^k) :
    padicValNat 2 (2^k*n+r) = padicValNat 2 r ∧ padicValNat 2 r < k := by
  have small : padicValNat 2 r < k := by
    by_contra! bad
    have d := (padicValNat_dvd_iff_le hr.ne').mpr bad
    exact lt.not_ge (Nat.le_of_dvd hr d)
  have dv (j : ℕ) (hj : j ≤ k) :
      j ≤ padicValNat 2 (2^k*n+r) ↔ j ≤ padicValNat 2 r := by
    rw [← padicValNat_dvd_iff_le (show 2^k*n+r ≠ 0 by omega),
      ← padicValNat_dvd_iff_le hr.ne']
    have left : 2^j ∣ 2^k*n := dvd_mul_of_dvd_left (pow_dvd_pow 2 hj) n
    refine ⟨fun h => ?_,fun h => dvd_add left h⟩
    simpa using Nat.dvd_sub h left
  have lo := (dv _ small.le).mpr le_rfl
  have hi := (dv (padicValNat 2 r+1) small).not.mpr (by omega)
  exact ⟨by omega,small⟩

lemma local_val {p : ℕ} (hp : p.Prime) (odd : Odd p) (a : ℕ) :
    padicValNat 2 (sigma 1 (p^a)) =
      if Odd a then padicValNat 2 (p+1) + padicValNat 2 (a+1) - 1 else 0 := by
  have op := Nat.odd_iff.mp odd
  rw [sigma_one_apply_prime_pow hp]
  split
  · rename_i oa
    have lte := padicValNat.pow_two_sub_one hp.one_lt
      (by omega) (show a+1 ≠ 0 by omega) (Nat.even_iff.mpr (by
        have := Nat.odd_iff.mp oa
        omega))
    have pos : 0 < ∑ i ∈ range (a+1), p^i := by rw [geom_sum_succ]; omega
    rw [← geom_sum_mul_of_one_le hp.one_lt.le,
      padicValNat.mul pos.ne' (Nat.sub_pos_of_lt hp.one_lt).ne'] at lte
    omega
  · rename_i ea
    apply padicValNat.eq_zero_of_not_dvd
    have even := Nat.even_iff.mp (Nat.not_odd_iff_even.mp ea)
    have par (j : ℕ) : (∑ i ∈ range j, p^i) % 2 = j%2 := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ,Nat.add_mod,ih,Nat.odd_iff.mp (odd.pow : Odd (p^j))]
        omega
    have := par (a+1)
    omega

lemma sigma_factorization {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p) := by
  rw [IsMultiplicative.multiplicative_factorization (sigma 1) isMultiplicative_sigma hn,
    Finsupp.prod,Nat.support_factorization]

lemma total_val {n : ℕ} (hn : n ≠ 0) (odd : Odd n) :
    let A := n.primeFactors.filter fun p => Odd (n.factorization p)
    A.card ≤ padicValNat 2 (sigma 1 n) ∧
    (∑ p ∈ A, (padicValNat 2 (p+1) + padicValNat 2 (n.factorization p+1) - 1))
      = padicValNat 2 (sigma 1 n) := by
  intro A
  suffices eq : (∑ p ∈ A, (padicValNat 2 (p+1) +
      padicValNat 2 (n.factorization p+1) - 1)) = padicValNat 2 (sigma 1 n) by
    refine ⟨?_,eq⟩
    rw [← eq]
    have one (x : ℕ) (o : Odd x) : 1 ≤ padicValNat 2 (x+1) := by
      rw [← padicValNat_dvd_iff_le (by omega),pow_one]
      have := Nat.odd_iff.mp o
      omega
    calc
      _ = ∑ _p ∈ A, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p mem
        obtain ⟨m,h⟩ := mem_filter.mp mem
        have := one p (odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors m))
        have := one _ h
        omega
  have nz (p : ℕ) (m : p ∈ n.primeFactors) : sigma 1 (p^n.factorization p) ≠ 0 :=
    (sigma_pos_iff.mpr (Nat.pow_pos (Nat.prime_of_mem_primeFactors m).pos)).ne'
  rw [sigma_factorization hn, ← Nat.factorization_def _ Nat.prime_two,
    Nat.factorization_prod_apply nz]
  unfold A
  rw [sum_filter]
  refine sum_congr rfl ?_
  intro p m
  rw [Nat.factorization_def _ Nat.prime_two,local_val (Nat.prime_of_mem_primeFactors m)
    (odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors m))]

lemma square_of_empty {n : ℕ} (hn : n ≠ 0)
    (empty : (n.primeFactors.filter fun p => Odd (n.factorization p)).card = 0) :
    IsSquare n := by
  have even (p : ℕ) (m : p ∈ n.primeFactors) : n.factorization p % 2 = 0 := by
    apply Nat.even_iff.mp
    apply Nat.not_odd_iff_even.mp
    intro h
    have mem : p ∈ n.primeFactors.filter (fun x => Odd (n.factorization x)) :=
      mem_filter.mpr ⟨m,h⟩
    rw [card_eq_zero.mp empty] at mem
    exact notMem_empty _ mem
  refine ⟨∏ p ∈ n.primeFactors, p^(n.factorization p/2),?_⟩
  rw [← pow_two,← prod_pow]
  apply (Nat.prod_factorization_pow_eq_self hn).symm.trans
  refine prod_congr rfl ?_
  intro p m
  rw [← pow_mul,show n.factorization p/2*2 = n.factorization p by
    have := even p m
    omega]

/-- All local divisor sums in the quasiperfect case have restricted prime support. -/
lemma quasi_residue {n : ℕ} (hn : n ≠ 0) (sq : IsSquare n) (eq : sigma 1 n = 2*n+1)
    (p : ℕ) (mem : p ∈ n.primeFactors) (q : ℕ) (prime : q.Prime)
    (div : q ∣ sigma 1 (p^n.factorization p)) : q%8 = 1 ∨ q%8 = 3 := by
  have full : q ∣ 2*n+1 := by
    rw [← eq,sigma_factorization hn]
    exact div.trans (Finset.dvd_prod_of_mem _ mem)
  have ne : q ≠ 2 := by rintro rfl; omega
  let : Fact q.Prime := ⟨prime⟩
  apply (ZMod.exists_sq_eq_neg_two_iff ne).mp
  obtain ⟨u,rfl⟩ := sq
  have zero := (ZMod.natCast_eq_zero_iff _ q).mpr full
  push_cast at zero
  refine ⟨2*(u : ZMod q),?_⟩
  linear_combination -2 * zero

theorem main : H1 → H2 → H3 → OMA.R_oeis_a387423_R1.H2 := by
  intro quasi large cubic n hn odd k r hk hr eq
  rcases Nat.eq_zero_or_pos r with zero|pos
  · exact ⟨k,by simpa [zero] using eq⟩
  exfalso
  have count := cubic n (2^k) hn odd (by omega)
  rw [show (2^k)^3 = 8^k by rw [← pow_mul,mul_comm k,pow_mul]; rfl] at count
  obtain ⟨same,small⟩ := residual_val (n := n) pos hr
  obtain ⟨lower,total⟩ := total_val (show n ≠ 0 by omega) odd
  rw [eq,same] at lower total
  rcases eq_or_lt_of_le hk with one|big
  · subst k
    have empty := Nat.eq_zero_of_le_zero (lower.trans (Nat.le_of_lt_succ small))
    norm_num at count hr
    have h : r = 1 := by omega
    have sigmaeq : sigma 1 n = 2*n+1 := by simpa [h] using eq
    have square := square_of_empty (show n ≠ 0 by omega) empty
    exact quasi n hn odd square (by omega) (quasi_residue (by omega) square sigmaeq) sigmaeq
  · exact large n k r hn odd big pos hr count lower small total eq

end OMA.R_oeis_a387423_R1_H2_R2

