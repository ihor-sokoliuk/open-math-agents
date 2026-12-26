import OMAReductions.R_mo_368675_R2_H3_R1

/-! # Removing one primary part of a multiperfect number
The original multiplier branch is due to @bigdegenenergy. The reduced fraction
of the divisor sums determines the primary part even before its base is known.
-/
namespace PowerfulCofactor

theorem reconstruction : OMA.R_mo_368675_R2_H3_R1.H2 := by
  intro M k p e hM hp cop he
  let P := p^e
  let F := ArithmeticFunction.sigma 1 P
  let L := ∑ i ∈ Finset.range e, p^i
  let S := ArithmeticFunction.sigma 1 M
  let K := k*M
  let D := K-S
  let g := S.gcd K
  have geom : F = ∑ i ∈ Finset.range (e+1), p^i :=
    ArithmeticFunction.sigma_one_apply_prime_pow hp
  have tail : F=P+L := geom.trans geom_sum_succ'
  have head : F=p*L+1 := geom.trans geom_sum_succ
  have cp : p.Coprime F := by rw [head]; change p.gcd (p*L+1) = 1; simp
  have reduced : P.Coprime F := cp.pow_left e
  have pp : 0<P := pow_pos hp.pos _
  have sig := ArithmeticFunction.isMultiplicative_sigma (k:=1) |>.map_mul_of_coprime (cop.pow_left e)
  change ArithmeticFunction.sigma 1 (P*M)=F*S at sig
  have lower : p+1 ≤ L := calc
    _ = ∑ i ∈ Finset.range 2, p^i := geom_sum_two.symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono he)
  change (ArithmeticFunction.sigma 1 (P*M)=k*(P*M)) ↔
    0<g ∧ 0<D ∧ S=g*P ∧ K=g*F ∧ K=p*D+g ∧ (p+1)*g≤D ∧ p=(K-1)/D
  constructor
  · intro perfect
    have cross : F*S=P*K := by rw [←sig,perfect]; dsimp [K]; ring
    obtain ⟨c,hc⟩ := reduced.dvd_of_dvd_mul_left (show P ∣ F*S from ⟨K,cross⟩)
    have sc : S=c*P := by rw [hc,Nat.mul_comm]
    have kc : K=c*F := Nat.eq_of_mul_eq_mul_left pp (by rw [sc] at cross; nlinarith only [cross])
    have gc : g=c := by
      change Nat.gcd S K=c
      rw [sc,kc,Nat.gcd_mul_left,reduced.gcd_eq_one,Nat.mul_one]
    have pos : 0<c := by
      have spos : 0<S := ArithmeticFunction.sigma_pos_iff.mpr hM
      by_contra! small
      simp [show c=0 by omega] at sc
      omega
    have dEq : D=c*L := by
      have sum : K=S+c*L := by rw [kc,sc,tail];ring
      change K-S=c*L
      omega
    have dpos : 0<D := by rw [dEq]; exact Nat.mul_pos pos (by omega)
    have remn : K=p*D+c := by rw [kc,dEq,head];ring
    have bound : (p+1)*c≤D := by rw [dEq,Nat.mul_comm c L];exact Nat.mul_le_mul_right c lower
    have cd : c≤D := by
      have mul := Nat.mul_le_mul_right c (show 1≤p+1 by omega)
      omega
    refine ⟨gc.symm ▸ pos,dpos,gc.symm ▸ sc,gc.symm ▸ kc,gc.symm ▸ remn,gc.symm ▸ bound,?_⟩
    symm
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul,Nat.one_mul]
      omega
  · rintro ⟨_,_,sEq,kEq,_,_,_⟩
    rw [sig,sEq]
    change F*(g*P)=k*(P*M)
    calc
      _ = P*K := by rw [kEq];ring
      _ = _ := by dsimp [K];ring

/-- The endpoints are strict; the stronger defect bound is part of reconstruction. -/
theorem strictInterval {M k p e : ℕ} (hM : 0<M) (hp : p.Prime) (cop : p.Coprime M)
    (he : 2≤e) (mult : ArithmeticFunction.sigma 1 (p^e*M)=k*(p^e*M)) :
    let S := ArithmeticFunction.sigma 1 M
    let D := k*M-S
    S < p*D ∧ p*D < k*M := by
  obtain ⟨gp,dp,_,_,remn,bound,_⟩ := (reconstruction M k p e hM hp cop he).mp mult
  let g := (ArithmeticFunction.sigma 1 M).gcd (k*M)
  let D := k*M-ArithmeticFunction.sigma 1 M
  change k*M=p*D+g at remn
  change (p+1)*g≤D at bound
  change 0<g at gp
  change 0<D at dp
  have le := Nat.mul_le_mul_right g (show 2≤p+1 by have := hp.two_le;omega)
  change ArithmeticFunction.sigma 1 M<p*D ∧ p*D<k*M
  have sub : D=k*M-ArithmeticFunction.sigma 1 M := rfl
  omega

/-- The base and exponent of a multiperfect extension are unique for fixed M,k. -/
theorem uniqueExtension {M k p q e f : ℕ} (hM : 0<M)
    (hp : p.Prime) (hq : q.Prime) (cp : p.Coprime M) (cq : q.Coprime M)
    (he : 2≤e) (hf : 2≤f)
    (first : ArithmeticFunction.sigma 1 (p^e*M)=k*(p^e*M))
    (second : ArithmeticFunction.sigma 1 (q^f*M)=k*(q^f*M)) :
    p=q ∧ e=f := by
  obtain ⟨gp,_,sp,_,_,_,pp⟩ := (reconstruction M k p e hM hp cp he).mp first
  obtain ⟨_,_,sq,_,_,_,pq⟩ := (reconstruction M k q f hM hq cq hf).mp second
  have eq := pp.trans pq.symm
  rw [← eq] at sq
  exact ⟨eq,Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_left gp (sp.symm.trans sq))⟩


/-- At the exact cofactor test, the parent assertion excludes every surviving
candidate, so the remaining hypothesis has the same force as the parent. -/
theorem recover (parent : OMA.R_mo_368675_R2.H3) : OMA.R_mo_368675_R2_H3_R1.H1 := by
  intro M k mp kbig powerful
  let S := ArithmeticFunction.sigma 1 M
  let K := k*M
  let D := K-S
  let g := S.gcd K
  let T := S/g
  let p := (K-1)/D
  change 0<D → (p+1)*g≤D → p.Prime → p.Coprime M →
    (∀ q : ℕ, q.Prime → q ∣ M → p<q) → 2≤T.factorization p →
    p^(T.factorization p)=T → ArithmeticFunction.sigma 1 T ≠ K/g
  intro _ _ hp cop _ e2 eT sigT
  let e := T.factorization p
  have tp : 0<T := eT ▸ pow_pos hp.pos _
  have Tlarge : 1<T := by
    rw [← eT]
    exact Nat.one_lt_pow (by omega) hp.one_lt
  have nlarge : 1<T*M := Tlarge.trans_le (Nat.le_mul_of_pos_right _ mp)
  have sEq : g*T=S := Nat.mul_div_cancel_left' (Nat.gcd_dvd_left S K)
  have kEq : g*(K/g)=K := Nat.mul_div_cancel_left' (Nat.gcd_dvd_right S K)
  have cm : T.Coprime M := eT ▸ cop.pow_left _
  have sol : ArithmeticFunction.sigma 1 (T*M) = k*(T*M) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cm,sigT]
    change (K/g)*S=k*(T*M)
    calc
      _ = (g*(K/g))*T := by rw [←sEq];ring
      _ = _ := by rw [kEq];dsimp [K];ring
  obtain ⟨q,hq,one⟩ := parent (T*M) k nlarge kbig sol
  rw [Nat.factorization_mul tp.ne' mp.ne',Finsupp.add_apply] at one
  by_cases eq : q=p
  · subst q; omega
  · have zero : T.factorization q=0 := by
      conv_lhs => rw [←eT,Nat.factorization_pow,hp.factorization]
      simp [Finsupp.single_apply,eq,Ne.symm eq]
    exact powerful q hq (by omega)

end PowerfulCofactor

theorem OMA.solution : OMA.R_mo_368675_R2_H3_R1.H2 := PowerfulCofactor.reconstruction
