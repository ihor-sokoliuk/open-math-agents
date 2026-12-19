import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H1_R3
/-!
# Two source factors of the exceptional simple prime

The factors indexed by 3, q, and its supplier p jointly force the product
2(q+1)(p+1) to divide n. Write q+1=2^u L and (p+1)/q=2^v M with odd L,M.
A common odd prime of L and M is repeated, differs from 3 and q, and its
sixfold multiple divides q+1. If v is odd, M itself supplies a repeated
prime 2 modulo 3. The remaining bounds concern coprime odd parts or this
specific collision of source factors.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H1_R3_H1_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (pmod_two_odd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1 (mem_S_of)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    1 / 60 < ∑ z ∈ S, (1 : ℚ) / z →
    (∃ q ∈ n.primeFactors, 23 ≤ q ∧ q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ ∃ k, p+1 = q*k ∧ k%6 = 4 ∧ ¬ q ∣ k ∧
          ∃ u v L M : ℕ, q+1 = 2^u*L ∧ k = 2^v*M ∧ ¬ 2 ∣ L ∧ ¬ 2 ∣ M ∧
            0 < u ∧ 0 < v ∧ 3 ∣ L ∧ ¬ 9 ∣ L ∧ ¬ 3 ∣ M ∧
            2^(u+v+1)*L*M*q ∣ n ∧ u+v+1 ≤ padicValNat 2 n ∧
            6*L.gcd M ∣ q+1 ∧ (L.gcd M)^2 ∣ n ∧
            (∀ z ∈ n.primeFactors, q ∣ 1+z^n.factorization z → z=p) ∧
            (v%2 = 1 → ∃ r ∈ S, r%3 = 2 ∧ r ≠ q ∧ r ∣ M) ∧ L.Coprime M))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    1 / 60 < ∑ z ∈ S, (1 : ℚ) / z →
    (∃ q ∈ n.primeFactors, 23 ≤ q ∧ q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ ∃ k, p+1 = q*k ∧ k%6 = 4 ∧ ¬ q ∣ k ∧
          ∃ u v L M : ℕ, q+1 = 2^u*L ∧ k = 2^v*M ∧ ¬ 2 ∣ L ∧ ¬ 2 ∣ M ∧
            0 < u ∧ 0 < v ∧ 3 ∣ L ∧ ¬ 9 ∣ L ∧ ¬ 3 ∣ M ∧
            2^(u+v+1)*L*M*q ∣ n ∧ u+v+1 ≤ padicValNat 2 n ∧
            6*L.gcd M ∣ q+1 ∧ (L.gcd M)^2 ∣ n ∧
            (∀ z ∈ n.primeFactors, q ∣ 1+z^n.factorization z → z=p) ∧
            (v%2 = 1 → ∃ r ∈ S, r%3 = 2 ∧ r ≠ q ∧ r ∣ M) ∧ (∃ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ q ∧ r ∣ L ∧ r ∣ M ∧ 6*r ∣ q+1)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

theorem joint_source {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1) (hq : q ∈ n.primeFactors) (hqe : n.factorization q = 1)
    (hp : p ∈ n.primeFactors) (hpe : n.factorization p % 2 = 1)
    (hq3 : q ≠ 3) (hp3 : p ≠ 3) (hpq : p ≠ q) :
    2*(q+1)*(p+1) ∣ n := by
  classical
  let f := fun r : ℕ => 1+r^n.factorization r
  have three : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,h3]
    decide
  have sub : ({3,q,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  have small : (∏ r ∈ ({3,q,p} : Finset ℕ), f r) ∣ 2*n := by
    rw [← prod_eq_two_mul h]
    exact Finset.prod_dvd_prod_of_subset _ _ _ sub
  have calcprod : (∏ r ∈ ({3,q,p} : Finset ℕ), f r) =
      4*(q+1)*(1+p^n.factorization p) := by
    simp [f,hq3.symm,hp3.symm,hpq.symm,h3,hqe]
    ring
  rw [calcprod] at small
  have dp : p+1 ∣ 1+p^n.factorization p := by
    simpa [add_comm] using one_add_pow_dvd_of_odd_mul (z := p) (e0 := 1) hpe
  have large := (Nat.mul_dvd_mul_left (4*(q+1)) dp).trans small
  apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
  rw [show 2*(2*(q+1)*(p+1))=4*(q+1)*(p+1) by ring]
  exact large

theorem odd_quotients {n p q k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hq : q ∈ n.primeFactors) (hq23 : 23 ≤ q) (hq3 : q%3 = 2) (hq9 : q%9 ≠ 8)
    (uniq : ∀ r ∈ n.primeFactors, r%3 = 2 → n.factorization r%2 = 1 → r=q)
    (hk : p+1=q*k) (k6 : k%6=4) (kq : ¬ q ∣ k) (joint : 2*(q+1)*(p+1) ∣ n) :
    ∃ u v L M : ℕ, q+1 = 2^u*L ∧ k = 2^v*M ∧ ¬ 2 ∣ L ∧ ¬ 2 ∣ M ∧
      0 < u ∧ 0 < v ∧ 3 ∣ L ∧ ¬ 9 ∣ L ∧ ¬ 3 ∣ M ∧
      2^(u+v+1)*L*M*q ∣ n ∧ u+v+1 ≤ padicValNat 2 n ∧
      (v%2 = 1 → ∃ r ∈ S, r%3 = 2 ∧ r ≠ q ∧ r ∣ M) := by
  have primeQ := Nat.prime_of_mem_primeFactors hq
  have oddQ := primeQ.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨u,L,hL,eL⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : q+1 ≠ 0) 2 (by decide)
  obtain ⟨v,M,hM,eM⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : k ≠ 0) 2 (by decide)
  have hu : 0 < u := by
    by_contra! zero
    have : u=0 := by omega
    simp [this] at eL
    omega
  have hv : 0 < v := by
    by_contra! zero
    have : v=0 := by omega
    simp [this] at eM
    omega
  have l9 : ¬ 9 ∣ L := fun hd => (by omega : ¬ 9 ∣ q+1) (eL ▸ hd.trans (dvd_mul_left _ _))
  have m3 : ¬ 3 ∣ M := fun hd => (by omega : ¬ 3 ∣ k) (eM ▸ hd.trans (dvd_mul_left _ _))
  have l3 : 3 ∣ L := by
    have hdiv : 3 ∣ 2^u*L := eL ▸ (by omega : 3 ∣ q+1)
    rcases Nat.prime_three.dvd_mul.mp hdiv with hd | hd
    · exact False.elim ((by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd))
    · exact hd
  have jt : 2^(u+v+1)*L*M*q ∣ n := by
    convert joint using 1
    rw [hk,eL,eM,pow_succ,pow_add]; ring
  have twoBudget := (padicValNat_dvd_iff_le (p := 2) h.2.ne').mp
    ((dvd_mul_right (2^(u+v+1)) (L*M*q)).trans (by simpa only [Nat.mul_assoc] using jt))
  refine ⟨u,v,L,M,eL,eM,hL,hM,hu,hv,l3,l9,m3,jt,twoBudget,?_⟩
  intro vv
  have twop := pmod_two_odd (q := 2) (by decide) vv
  have mmod : M%3=2 := by
    have e := congrArg (· % 3) eM
    change k%3=(2^v*M)%3 at e
    rw [Nat.mul_mod,twop] at e
    omega
  obtain ⟨r,pr,rm,r3⟩ := exists_prime_mod3 M mmod
  have rk := rm.trans (show M ∣ k from ⟨2^v,by rw [eM,Nat.mul_comm]⟩)
  have rq : r ≠ q := fun he => kq (he ▸ rk)
  have rn : r ∣ n := rm.trans ((dvd_mul_left M (2^(u+v+1)*L)).trans
    ((dvd_mul_right (2^(u+v+1)*L*M) q).trans jt))
  exact ⟨r,mem_S_of h hS uniq pr (fun he => hM (he ▸ rm)) r3 rq rn,r3,rq,rm⟩

/-- The entire common odd factor, including multiplicities, satisfies both constraints. -/
theorem common_cofactor {n q u v L M : ℕ} (eL : q+1 = 2^u*L) (hu : 0<u)
    (l3 : 3 ∣ L) (m3 : ¬ 3 ∣ M) (jt : 2^(u+v+1)*L*M*q ∣ n) :
    6*L.gcd M ∣ q+1 ∧ (L.gcd M)^2 ∣ n := by
  have cp : Nat.Coprime 3 (L.gcd M) := Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun hd => m3 (hd.trans (Nat.gcd_dvd_right L M)))
  have h3 := cp.mul_dvd_of_dvd_of_dvd l3 (Nat.gcd_dvd_left L M)
  have h2 : 2 ∣ 2^u := dvd_pow_self 2 (by omega)
  have hj := Nat.mul_dvd_mul h2 h3
  have hs := Nat.mul_dvd_mul (Nat.gcd_dvd_left L M) (Nat.gcd_dvd_right L M)
  constructor
  · rw [eL,show 6*L.gcd M = 2*(3*L.gcd M) by ring]
    exact hj
  · rw [pow_two]
    apply hs.trans
    exact (show L*M ∣ 2^(u+v+1)*L*M*q from ⟨2^(u+v+1)*q,by ring⟩).trans jt

theorem sole_supplier {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hqe : n.factorization q = 1) (hq2 : q ≠ 2)
    (hp : p ∈ n.primeFactors) (hpq : q ∣ 1+p^n.factorization p) :
    ∀ z ∈ n.primeFactors, q ∣ 1+z^n.factorization z → z=p := by
  intro z hz hzq
  by_contra hne
  have sq := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.two_src h hz hp hne hzq hpq
  have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.le_fact_of_sq h.2.ne'
    (Nat.prime_of_mem_primeFactors hq) hq2 sq
  omega

theorem shared_prime {n q k u L M v : ℕ} {S : Finset ℕ}
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (eL : q+1 = 2^u*L) (eM : k=2^v*M) (hM : ¬ 2 ∣ M) (m3 : ¬3 ∣ M)
    (q3 : q%3=2) (hu : 0<u) (kq : ¬q ∣ k) (jt : 2^(u+v+1)*L*M*q ∣ n)
    (cop : ¬ L.Coprime M) :
    ∃ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ q ∧ r ∣ L ∧ r ∣ M ∧ 6*r ∣ q+1 := by
  obtain ⟨r,pr,rl,rm⟩ := Nat.Prime.not_coprime_iff_dvd.mp cop
  have r2 : r ≠ 2 := fun he => hM (he ▸ rm)
  have r3 : r ≠ 3 := fun he => m3 (he ▸ rm)
  have rk := rm.trans (show M ∣ k from ⟨2^v,by rw [eM,Nat.mul_comm]⟩)
  have rq : r ≠ q := fun he => kq (he ▸ rk)
  have div : L*M ∣ n := by
    apply dvd_trans _ jt
    exact ⟨2^(u+v+1)*q,by ring⟩
  have rSq : r^2 ∣ n := by simpa [pow_two] using (Nat.mul_dvd_mul rl rm).trans div
  have r6 : r.Coprime 6 := pr.coprime_iff_not_dvd.mpr (by
    change ¬r∣2*3
    intro hd
    rcases pr.dvd_mul.mp hd with h | h
    · exact r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
    · exact r3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp h))
  have rplus := rl.trans (show L ∣ q+1 from ⟨2^u,by rw [eL,Nat.mul_comm]⟩)
  have two : 2 ∣ q+1 := eL ▸ (dvd_pow_self 2 (by omega : u ≠ 0)).trans (dvd_mul_right _ _)
  have six : 6 ∣ q+1 := by omega
  exact ⟨r,(hS r).mpr ⟨pr,r2,rSq⟩,pr,r2,r3,rq,rl,rm,r6.symm.mul_dvd_of_dvd_of_dvd six rplus⟩

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H1_R3.H1 := by
  rintro ⟨A, good⟩ ⟨B, bad⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS card sparse h3 evenA dense hex src
  obtain ⟨q,hqn,hq23,hq3,hq9,hqe,uniq,fer,allfer,f17,f65,nine,
    p,hpn,pq,qs,pe,p3,de,k,eq,k6,kq⟩ := hex
  have joint := joint_source hn h3 hqn hqe hpn pe (by omega) (by omega) pq
  obtain ⟨u,v,L,M,eL,eM,hL,hM,hu,hv,l3,l9,m3,jt,bd,extra⟩ :=
    odd_quotients hn S hS hqn hq23 hq3 hq9 uniq eq k6 kq joint
  obtain ⟨gsix,gsq⟩ := common_cofactor eL hu l3 m3 jt
  have only := sole_supplier hn hqn hqe (by omega) hpn qs
  by_cases cop : L.Coprime M
  · apply le_trans _ (le_max_left A B)
    apply good n hn S hS card sparse h3 evenA dense _ src
    exact ⟨q,hqn,hq23,hq3,hq9,hqe,uniq,fer,allfer,f17,f65,nine,
      p,hpn,pq,qs,pe,p3,de,k,eq,k6,kq,u,v,L,M,eL,eM,hL,hM,hu,hv,l3,l9,m3,jt,bd,gsix,gsq,only,extra,cop⟩
  · have hit := shared_prime hS eL eM hM m3 hq3 hu kq jt cop
    apply le_trans _ (le_max_right A B)
    apply bad n hn S hS card sparse h3 evenA dense _ src
    exact ⟨q,hqn,hq23,hq3,hq9,hqe,uniq,fer,allfer,f17,f65,nine,
      p,hpn,pq,qs,pe,p3,de,k,eq,k6,kq,u,v,L,M,eL,eM,hL,hM,hu,hv,l3,l9,m3,jt,bd,gsix,gsq,only,extra,hit⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H1_R3_H1_R1
