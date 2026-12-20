import OMAReductions.R_oeis_a072868_R1_H2_R2
import Mathlib

/-!
# Recovering the full prime-power partner from the odd square alone

Credit: @ihor-sokoliuk

Write k = NU with N = 2^a and U odd. Put S = σ(U), D = S−U and
T = k−p^(2e+1). Then S = 2ND+T and pT+1 = NU. The odd part of p+1
forces p > 4N and hence 4T < U. Thus 2N is the leading binary power
of S/D. This recovers T and p without first removing any odd prime.
The single-power case T = 1 and higher powers have separate tests.

Uses geom_two from
https://github.com/lefttosolve2/open-math-agents/blob/57625fe98df5790b79b16de51efa06368efd4297/reductions/oeis-a072868.R1.lean#L20
-/

namespace OMA.R_oeis_a072868_R1_H2_R2_H1_R1

open ArithmeticFunction Finset

/-- The almost-perfect case. The recovered logarithm must be even. -/
def H1 : Prop :=
  ∀ u : ℕ, 1 < u → Odd u →
    let U := u^2
    let S := sigma 1 U
    let D := S-U
    let L := Nat.log 2 (S/D)
    let N := 2^(L-1)
    2 ≤ L → Even L → (∀ d : ℕ, 1 < d → d ∣ U → 2*N ≤ d) →
    S = 2*N*D + 1 → ¬ (N*U-1).Prime

/-- Higher powers. Both the putative prime and exponent are determined
by u, including the exact division and the small remainder test. -/
def H2 : Prop :=
  ∀ u : ℕ, 1 < u → Odd u →
    let U := u^2
    let S := sigma 1 U
    let D := S-U
    let L := Nat.log 2 (S/D)
    let N := 2^(L-1)
    let T := S-2*N*D
    let p := (N*U-1)/T
    let R := N*U-T
    let h := Nat.log p R
    2 ≤ L → (∀ d : ℕ, 1 < d → d ∣ U → 2*N ≤ d) →
    4*N < p → p.Prime → p*(p+1)+1 ≤ T → 4*T < U →
    p*T+1 = N*U → p+1 ∣ N*U → 3 ≤ h → Odd h → R ≠ p^h

/-- Dyadic recovery, independent of whether p is prime or the partner
is a power of p. -/
def H3 : Prop :=
  ∀ a U p T : ℕ, 1 < U → Odd p → (∀ j : ℕ, p+1 ≠ 2^j) → p+1 ∣ 2^a*U →
    0 < T → p*T+1 = 2^a*U →
    let S := sigma 1 U
    let D := S-U
    S = 2*2^a*D + T →
    4*2^a < p ∧ 4*T < U ∧ Nat.log 2 (S/D) = a+1 ∧
      ∀ d : ℕ, 1 < d → d ∣ U → 2*2^a ≤ d

/-- The odd component of an integer having odd divisor sum is a square. -/
lemma odd_square {U : ℕ} (odd : Odd U) (sum : Odd (sigma 1 U)) :
    ∃ u : ℕ, U = u^2 := by
  have nz : U ≠ 0 := by have := Nat.odd_iff.mp odd; omega
  have even (q : ℕ) (mem : q ∈ U.primeFactors) : U.factorization q % 2 = 0 := by
    have prime := Nat.prime_of_mem_primeFactors mem
    have oq := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors mem)
    have div : sigma 1 (q^U.factorization q) ∣ sigma 1 U := by
      rw [IsMultiplicative.multiplicative_factorization (sigma 1) isMultiplicative_sigma nz,
        Finsupp.prod,Nat.support_factorization]
      exact Finset.dvd_prod_of_mem _ mem
    have val := Nat.odd_iff.mp (sum.of_dvd_nat div)
    have parity (j : ℕ) : (∑ i ∈ range j, q^i) % 2 = j%2 := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ,Nat.add_mod,ih,Nat.odd_iff.mp (oq.pow : Odd (q^j))]
        omega
    rw [sigma_one_apply_prime_pow prime, parity] at val
    omega
  refine ⟨∏ q ∈ U.primeFactors, q^(U.factorization q/2), ?_⟩
  rw [← Finset.prod_pow]
  apply (Nat.prod_factorization_pow_eq_self nz).symm.trans
  refine Finset.prod_congr rfl ?_
  intro q mem
  rw [← pow_mul,show U.factorization q / 2 * 2 = U.factorization q by
    have := even q mem
    omega]

lemma geom_identity (p e : ℕ) :
    let k := (p+1) * ∑ j ∈ range (e+1), p^(2*j)
    p*k+1 = k+p*p^(2*e+1) := by
  dsimp only
  induction e with
  | zero => simp; ring
  | succ e ih =>
    rw [sum_range_succ (f := fun j => p^(2*j)) (e+1)]
    rw [show 2*(e+1) = 2*e+1+1 by omega, pow_succ p (2*e+1+1),pow_succ p (2*e+1)]
    linarith only [ih]

lemma odd_exponent {a u p : ℕ} (ha : 0 < a) (hu : 1 < u) (hp : p.Prime)
    (eq : p+1 = 2^a*u^2) : Odd a := by
  by_contra! ne
  obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp ne
  have hj' : 0 < j := by omega
  let x := 2^j*u
  have eq' : p+1 = x*x := by rw [eq,hj,pow_add]; unfold x; ring
  have high : 2 < x := by
    have h : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj'
    unfold x
    nlinarith
  have factor : (x-1)*(x+1) = p := by
    have t : (x-1+1)*(x+1) = x*(x+1) := by rw [Nat.sub_add_cancel (by omega)]
    rw [add_mul,one_mul] at t
    linarith only [eq',t]
  have div : x-1 ∣ p := ⟨x+1,factor.symm⟩
  rcases hp.eq_one_or_self_of_dvd _ div with h|h
  · omega
  · nlinarith

lemma tail_lower {p e T : ℕ} (hp : 1 < p) (he : 0 < e)
    (eq : p*T+1 = T+p^(2*e+1)) : p*(p+1)+1 ≤ T := by
  have big : p^3 ≤ p^(2*e+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have left : (p-1)*T + 1 = p^(2*e+1) := by
    rw [Nat.sub_mul,one_mul]
    have : T ≤ p*T := by simpa using Nat.mul_le_mul_right T hp.le
    omega
  have right : (p-1)*(p*(p+1)+1)+1 = p^3 := by
    have h := congrArg (fun x => x*(p*(p+1)+1)) (Nat.sub_add_cancel hp.le)
    change (p-1+1)*(p*(p+1)+1) = p*(p*(p+1)+1) at h
    rw [add_mul,one_mul] at h
    linarith only [h]
  exact Nat.le_of_mul_le_mul_left (by omega) (show 0 < p-1 by omega)

lemma sum_identity {a U R T : ℕ} (odd : Odd U)
    (eq : sigma 1 (2^a*U) = 2^a*U+R) (split : 2^a*U = T+R) :
    sigma 1 U = 2*2^a*(sigma 1 U - U) + T := by
  have ge : U ≤ sigma 1 U := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have two : sigma 1 (2^a) + 1 = 2*2^a := by
    rw [sigma_one_apply_prime_pow Nat.prime_two, OMA.R_oeis_a072868_R1.geom_two, pow_succ']
  rw [isMultiplicative_sigma.map_mul_of_coprime (odd.coprime_two_left.pow_left a)] at eq
  have t := congrArg (fun x => x * sigma 1 U) two
  change (sigma 1 (2^a)+1) * sigma 1 U = 2*2^a*sigma 1 U at t
  rw [add_mul,one_mul,eq] at t
  rw [Nat.mul_sub]
  have le := Nat.mul_le_mul_left (2*2^a) ge
  rw [mul_assoc 2 (2^a) U] at le ⊢
  omega

lemma apply_tests (first : H1) (higher : H2) (recover : H3)
    {a u p e T : ℕ} (ha : 0 < a) (hu : 1 < u) (oddU : Odd u) (hp : p.Prime) (op : Odd p)
    (np : ∀ j : ℕ, p+1 ≠ 2^j) (div : p+1 ∣ 2^a*u^2)
    (ht : 0 < T) (eq : p*T+1 = 2^a*u^2) (split : 2^a*u^2 = T+p^(2*e+1))
    (hσ : sigma 1 (2^a*u^2) = 2^a*u^2+p^(2*e+1)) : False := by
  have sum := sum_identity (oddU.pow : Odd (u^2)) hσ split
  obtain ⟨high,small,log,large⟩ := recover a (u^2) p T (by nlinarith) op np div ht eq sum
  rcases Nat.eq_zero_or_pos e with h|h
  · subst e
    have one : T = 1 := by
      have t := eq.trans split
      simp only [mul_zero,zero_add,pow_one] at t
      have prod : (p-1)*T = (p-1)*1 := by
        rw [Nat.sub_mul,one_mul,mul_one]
        omega
      exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) prod
    subst T
    rw [mul_one] at eq
    have oa := odd_exponent ha hu hp eq
    have el : Even (a+1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp oa; omega)
    have test := first u hu oddU
    dsimp only at test
    rw [log,Nat.add_sub_cancel] at test
    exact test (by omega) el large sum (by rwa [← eq,Nat.add_sub_cancel])
  · have low := tail_lower hp.one_lt h (eq.trans split)
    have rem : sigma 1 (u^2)-2*2^a*(sigma 1 (u^2)-u^2) = T := by omega
    have prime : (2^a*u^2-1)/T = p := by
      rw [← eq,Nat.add_sub_cancel,Nat.mul_div_cancel _ ht]
    have rest : 2^a*u^2-T = p^(2*e+1) := by omega
    have test := higher u hu oddU
    dsimp only at test
    rw [log,Nat.add_sub_cancel,rem,prime,rest,Nat.log_pow hp.one_lt] at test
    exact test (by omega) large high hp low small eq div (by omega) ⟨e,by omega⟩ rfl

theorem main : H1 → H2 → H3 → OMA.R_oeis_a072868_R1_H2_R2.H1 := by
  intro first higher recover p e hp op
  let k := (p+1) * ∑ j ∈ range (e+1), p^(2*j)
  change (∀ a : ℕ, k ≠ 2^a) → (∀ a : ℕ, p+1 ≠ 2^a) → (¬ 6 ∣ p+1) →
    (0 < e → sigma 1 (p+1) ≤ 2*p) → sigma 1 k ≠ k+p^(2*e+1)
  intro nk np _ _ hσ
  let R := p^(2*e+1)
  have div : p+1 ∣ k := dvd_mul_right _ _
  have ev : Even k := Nat.even_mul.mpr (.inl (Nat.even_iff.mpr (by
    have := Nat.odd_iff.mp op
    omega)))
  have rel : p*k+1 = k+p*R := geom_identity p e
  have less : R < k := by
    by_contra! bad
    have le := Nat.mul_le_mul_left p bad
    have lp := hp.one_lt
    have pos : 0 < R := Nat.pow_pos hp.pos
    have low : p ≤ p*R := Nat.le_mul_of_pos_right p pos
    have parity := Nat.even_iff.mp ev
    have zero : k = 0 := by omega
    rw [zero,mul_zero] at rel
    omega
  let T := k-R
  have ht : 0 < T := Nat.sub_pos_of_lt less
  have split : k = T + p^(2*e+1) := (Nat.sub_add_cancel less.le).symm
  have eq : p*T+1 = k := by
    unfold T
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left p less.le
    omega
  obtain ⟨a,U,odd,dec⟩ := Nat.exists_eq_two_pow_mul_odd (show k ≠ 0 by omega)
  have ha : 0 < a := by
    by_contra! z
    rw [show a=0 by omega,pow_zero,one_mul] at dec
    exact Nat.not_even_iff_odd.mpr odd (dec ▸ ev)
  have os : Odd (sigma 1 U) := by
    have ok : Odd (sigma 1 k) := hσ.symm ▸ ev.add_odd (op.pow : Odd (p^(2*e+1)))
    rw [dec,isMultiplicative_sigma.map_mul_of_coprime (odd.coprime_two_left.pow_left a)] at ok
    exact (Nat.odd_mul.mp ok).2
  obtain ⟨u,rfl⟩ := odd_square odd os
  have ou : Odd u := odd.of_dvd_nat (dvd_pow_self _ (by decide : 2 ≠ 0))
  have hu : 1 < u := by
    have ne : u ≠ 1 := by
      intro h
      rw [h,one_pow,mul_one] at dec
      exact nk a dec
    have := Nat.odd_iff.mp ou
    omega
  rw [dec] at div eq split hσ
  exact apply_tests first higher recover ha hu ou hp op np div ht eq split hσ

end OMA.R_oeis_a072868_R1_H2_R2_H1_R1

