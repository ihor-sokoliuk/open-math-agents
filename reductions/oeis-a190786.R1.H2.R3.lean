import OMAReductions.R_oeis_a190786_R1

/-!
# Reconstructing the largest deleted prime power

For any full deletion, the quotient and remainder of 3A by the deficiency
3A−2σ(A) determine the only candidate prime and its only candidate exponent.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a190786_R1_H2_R3
open ArithmeticFunction Finset

/-- No odd cofactor with even valuations passes all the short remainder
tests and the final exact-power test for adjoining a new largest prime. -/
def H1 : Prop := ∀ A : ℕ, 1<A → Odd A → (∀ q, Even (A.factorization q)) →
  let D := 3*A-2*sigma 1 A
  let p := (3*A)/D
  let R := (3*A)%D
  let C := 1+(p-1)*((D+3)/R)
  let e := Nat.log p C
  0<D → p.Prime → Odd p → (∀ q ∈ A.primeFactors, q<p) →
  0<R → R ∣ D+3 → 2*(p+1) ∣ D+3 → R*(p+1)≤D+3 →
  2≤e → Even e → C≠p^e

/-- Exact characterization for every full odd-prime-power deletion, without
a restriction on the number of primes dividing the cofactor A. -/
def H2 : Prop := ∀ A p e : ℕ, 1<A → p.Prime → Odd p →
  A.Coprime p → 2≤e → Even e →
  let D := 3*A-2*sigma 1 A
  let R := (3*A)%D
  let C := 1+(p-1)*((D+3)/R)
  2*sigma 1 (A*p^e)=3*(A*p^e+1) ↔
    0<D ∧ (3*A)/D=p ∧ 0<R ∧ R ∣ D+3 ∧
    2*(p+1) ∣ D+3 ∧ R*(p+1)≤D+3 ∧ C=p^e

/-- Delete the complete power of the largest prime. What remains exceeds one
when the original number is not itself a prime power. -/
theorem delete_largest {n : ℕ} (hn : 1<n) (odd : Odd n)
    (even : ∀ p, Even (n.factorization p)) (notpower : ¬IsPrimePow n) :
    ∃ A p e : ℕ, 1<A ∧ Odd A ∧ (∀ q, Even (A.factorization q)) ∧ p.Prime ∧ Odd p ∧
     A.Coprime p ∧ 2≤e ∧ Even e ∧ (∀ q ∈ A.primeFactors, q<p) ∧ n=A*p^e := by
  have ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  let p := n.primeFactors.max' ne
  have mem : p∈n.primeFactors := Finset.max'_mem _ _
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp mem
  let e := n.factorization p
  let A := ordCompl[p] n
  have hn0 : n≠0 := by omega
  have eq : n=A*p^e := by rw [Nat.mul_comm]; exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have an : 0<A := Nat.ordCompl_pos p hn0
  have ep : 0<e := prime.factorization_pos_of_dvd hn0 dvd
  have big : 1<A := by
    by_contra! le
    have one : A=1 := by omega
    rw [one,one_mul] at eq
    exact notpower (eq ▸ (isPrimePow_pow_iff ep.ne').mpr prime.isPrimePow)
  have ad : A ∣ n := ⟨p^e,eq⟩
  have ae (q : ℕ) : Even (A.factorization q) := by
    change Even ((ordCompl[p] n).factorization q)
    rw [Nat.factorization_ordCompl]
    by_cases qp : q=p
    · subst q; simp
    · simpa [Finsupp.erase_ne qp] using even q
  have cp : A.Coprime p := (Nat.coprime_ordCompl prime hn0).symm
  have all (q : ℕ) (hq : q∈A.primeFactors) : q<p := by
    obtain ⟨pq,qd,_⟩ := Nat.mem_primeFactors.mp hq
    have qn := Nat.mem_primeFactors.mpr ⟨pq,qd.trans ad,hn0⟩
    have bound : q≤p := Finset.le_max' _ _ qn
    apply lt_of_le_of_ne bound
    rintro rfl
    exact Nat.not_dvd_ordCompl prime hn0 qd
  exact ⟨A,p,e,big,Odd.of_dvd_nat odd ad,ae,prime,Odd.of_dvd_nat odd dvd,cp,
    by obtain ⟨k,hk⟩ := even p; change _ ≤ n.factorization p; dsimp [e] at ep; omega,
    even p,all,eq⟩

theorem square_of_even_factors {A : ℕ} (ha : A≠0) (ev : ∀ q, Even (A.factorization q)) :
    IsSquare A := by
  let r := ∏ q ∈ A.primeFactors, q^((A.factorization q)/2)
  refine ⟨r,?_⟩

  rw [←pow_two]
  dsimp [r]
  rw [←Finset.prod_pow]
  calc
    A = ∏ q ∈ A.primeFactors, q^A.factorization q := (Nat.prod_factorization_pow_eq_self ha).symm
    _ = _ := by
      apply prod_congr rfl
      intro q _
      obtain ⟨k,eq⟩ := ev q
      rw [←pow_mul,show A.factorization q/2*2=A.factorization q by omega]

/-- The arithmetic input is also necessary: a surviving cofactor test
would build an actual counterexample in the assigned branch. -/
theorem residual_of_target (criterion : H2) (target : OMA.R_oeis_a190786_R1.H2) : H1 := by
  intro A large oa ae D p R C e dpos prime op largest rpos div paired short e2 even power
  have A0 : A≠0 := by omega
  have cp : A.Coprime p := by
    apply Nat.Coprime.symm
    apply prime.coprime_iff_not_dvd.mpr
    intro pd
    have bad := largest p (Nat.mem_primeFactors.mpr ⟨prime,pd,A0⟩)
    omega
  have full := (criterion A p e large prime op cp e2 even).mpr
    ⟨dpos,rfl,rpos,div,paired,short,power⟩
  let n := A*p^e
  have n0 : 0<n := Nat.mul_pos (by omega) (pow_pos prime.pos _)
  have on : Odd n := oa.mul op.pow
  obtain ⟨s,hs⟩ := square_of_even_factors A0 ae
  obtain ⟨k,hk⟩ := even
  have sq : n=(s*p^k)^2 := by dsimp [n]; rw [hs,hk,pow_add]; ring
  have mod1 : n%4=1 := by
    have no := Nat.odd_iff.mp on
    rw [sq,pow_two,Nat.mul_mod] at no ⊢
    have h : (s*p^k)%4=1 ∨ (s*p^k)%4=3 := by
      by_contra! z
      have bad : (s*p^k)%2=0 := by omega
      simp [bad] at no
    rcases h with h|h <;> rw [h]
  let m := (n+1)/2
  have mpos : 0 < m := by dsimp [m]; omega
  have om : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have nm : 2*m-1=n := by dsimp [m]; omega
  have vals (q : ℕ) : Even (n.factorization q) := by
    rw [sq,Nat.factorization_pow]
    simp [two_smul]
  have np : ¬IsPrimePow n := by
    rintro H
    obtain ⟨a,_,uniq⟩ := isPrimePow_iff_unique_prime_dvd.mp H
    have pp : p∣n := (dvd_pow_self p (by omega : e≠0)).trans (dvd_mul_left (p^e) A)
    let q := A.minFac
    have qp : q.Prime := Nat.minFac_prime (by omega)
    have qa : q∣A := Nat.minFac_dvd A
    have qn : q∣n := qa.trans (dvd_mul_right A _)
    have small := largest q (Nat.mem_primeFactors.mpr ⟨qp,qa,A0⟩)
    have u := uniq p ⟨prime,pp⟩
    have v := uniq q ⟨qp,qn⟩
    omega
  have no := target m mpos om (nm ▸ vals) (nm ▸ np)
  rw [nm] at no
  apply no
  change 2*sigma 1 n=3*(n+1) at full
  dsimp [m]; omega

theorem main : H1 → H2 → OMA.R_oeis_a190786_R1.H2 := by
  intro no reconstruct m pos odd all np eq
  let n := 2*m-1
  have big : 1<n := by
    by_contra! low
    have one : n=1 := by dsimp [n] at *; omega
    change sigma 1 n=3*m at eq
    rw [one] at eq
    simp at eq
    omega
  have on : Odd n := ⟨m-1,by dsimp [n]; omega⟩
  obtain ⟨A,p,e,bigA,oa,ae,pr,op,cp,e2,ee,largest,fac⟩ := delete_largest big on all np
  have full : 2*sigma 1 (A*p^e)=3*(A*p^e+1) := by
    change sigma 1 n=3*m at eq
    rw [←fac,eq]; dsimp [n]; omega
  obtain ⟨d,quo,r,div,paired,tiny,power⟩ := (reconstruct A p e bigA pr op cp e2 ee).mp full
  let D := 3*A-2*sigma 1 A
  let R := (3*A)%D
  let C := 1+(p-1)*((D+3)/R)
  change C=p^e at power
  have logeq : Nat.log p C=e := by rw [power,Nat.log_pow pr.one_lt]
  have fail := no A bigA oa ae
  dsimp only at fail
  change 0<D → ((3*A)/D).Prime → Odd ((3*A)/D) → (∀ q ∈ A.primeFactors, q<(3*A)/D) →
    0<R → R ∣ D+3 → 2*((3*A)/D+1) ∣ D+3 → R*((3*A)/D+1)≤D+3 →
    2≤Nat.log ((3*A)/D) (1+((3*A)/D-1)*((D+3)/R)) →
    Even (Nat.log ((3*A)/D) (1+((3*A)/D-1)*((D+3)/R))) →
    1+((3*A)/D-1)*((D+3)/R)≠((3*A)/D)^Nat.log ((3*A)/D) (1+((3*A)/D-1)*((D+3)/R)) at fail
  change (3*A)/D=p at quo
  rw [quo] at fail
  change _ → _ → _ → _ → _ → _ → _ → _ → 2≤Nat.log p C → Even (Nat.log p C) → C≠p^(Nat.log p C) at fail
  rw [logeq] at fail
  exact fail d pr op largest r div paired tiny e2 ee power

end OMA.R_oeis_a190786_R1_H2_R3
