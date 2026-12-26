import OMAReductions.R_mo_368675_R2

/-! # Recovering the removed prime power of a powerful multiperfect number

The multiplier-at-least-three branch is due to @bigdegenenergy. Here the deleted
prime is the least prime of the number. Its entire primary part is reconstructed
from the cofactor and the given multiplier.
-/
namespace OMA.R_mo_368675_R2_H3_R1

/-- For a powerful cofactor, exclude the one primary part allowed by its reduced
divisor-sum ratio, after checking its recovered base, size, and prime order. -/
def H1 : Prop :=
  ∀ M k : ℕ, 0 < M → 3 ≤ k →
    (∀ q : ℕ, q.Prime → M.factorization q ≠ 1) →
    let S := ArithmeticFunction.sigma 1 M
    let K := k*M
    let D := K-S
    let g := S.gcd K
    let T := S/g
    let p := (K-1)/D
    0 < D → (p+1)*g ≤ D → p.Prime → p.Coprime M →
    (∀ q : ℕ, q.Prime → q ∣ M → p < q) →
    2 ≤ T.factorization p → p^(T.factorization p)=T →
    ArithmeticFunction.sigma 1 T ≠ K/g

/-- Exact reconstruction under deletion, including the deficiency, the small
positive remainder and the unique quotient giving the base prime. -/
def H2 : Prop :=
  ∀ M k p e : ℕ, 0 < M → p.Prime → p.Coprime M → 2 ≤ e →
    let P := p^e
    let S := ArithmeticFunction.sigma 1 M
    let K := k*M
    let D := K-S
    let g := S.gcd K
    (ArithmeticFunction.sigma 1 (P*M)=k*(P*M) ↔
      0 < g ∧ 0 < D ∧ S=g*P ∧ K=g*ArithmeticFunction.sigma 1 P ∧
      K=p*D+g ∧ (p+1)*g ≤ D ∧ p=(K-1)/D)

theorem main : H1 → H2 → OMA.R_mo_368675_R2.H3 := by
  intro rule reconstruct n k nbig kbig perfect
  by_contra! bad
  let p := n.minFac
  let e := n.factorization p
  let M := n/p^e
  have nz : n ≠ 0 := by omega
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ n := Nat.minFac_dvd n
  have ep : 0<e := hp.factorization_pos_of_dvd nz pd
  have notone := bad p hp
  have e2 : 2≤e := by change e ≠ 1 at notone; omega
  have mp : 0<M := Nat.ordCompl_pos p nz
  have cop : p.Coprime M := Nat.coprime_ordCompl hp nz
  have decomp : p^e*M=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have powerful (q : ℕ) (hq : q.Prime) : M.factorization q ≠ 1 := by
    by_cases hqp : q=p
    · subst q
      change (ordCompl[p] n).factorization p ≠ 1
      rw [Nat.factorization_ordCompl,Finsupp.erase_same]
      decide
    · change (ordCompl[p] n).factorization q ≠ 1
      rw [Nat.factorization_ordCompl,Finsupp.erase_ne hqp]
      exact bad q hq
  have least (q : ℕ) (hq : q.Prime) (d : q ∣ M) : p<q := by
    have dn : q ∣ n := decomp ▸ (dvd_mul_of_dvd_right d (p^e))
    have le : p≤q := Nat.minFac_le_of_dvd hq.two_le dn
    have ne : p ≠ q := fun equal => hp.coprime_iff_not_dvd.mp cop (equal ▸ d)
    omega
  have mul : ArithmeticFunction.sigma 1 (p^e*M)=k*(p^e*M) := by rwa [decomp]
  obtain ⟨gp,dp,sEq,kEq,_,bound,primeEq⟩ := (reconstruct M k p e mp hp cop e2).mp mul
  let g := (ArithmeticFunction.sigma 1 M).gcd (k*M)
  have powerEq : ArithmeticFunction.sigma 1 M/g=p^e := by
    change ArithmeticFunction.sigma 1 M=g*(p^e) at sEq
    rw [sEq,Nat.mul_div_cancel_left _ gp]
  have sigEq : k*M/g=ArithmeticFunction.sigma 1 (p^e) := by
    change k*M=g*ArithmeticFunction.sigma 1 (p^e) at kEq
    rw [kEq,Nat.mul_div_cancel_left _ gp]
  have test := rule M k mp kbig powerful
  dsimp only at test
  change 0 < k*M-ArithmeticFunction.sigma 1 M → _ at test
  rw [← primeEq,powerEq,Nat.factorization_pow_self hp] at test
  exact test dp bound hp cop least e2 rfl sigEq.symm

end OMA.R_mo_368675_R2_H3_R1
