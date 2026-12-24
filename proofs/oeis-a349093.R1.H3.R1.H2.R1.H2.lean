import OMAReductions.R_oeis_a349093_R1_H3_R1_H2_R1

/-!
# Squarefree splitting and the critical-prime valuation window

For consecutive positive halves A and A+1 of product D t², factoring D
between its coprime sides leaves two coprime factors of a square, hence two
squares. The factors are uniquely recoverable by gcd and square root.
The squarefree-part indicators give exact slack windows for each prime.
The square tests modulo the opposite discriminant factor and the single-prime
parity test are unconditional. Reconstructing the fundamental Pell solution
proves that the global residual is equivalent to the assigned branch.

Credit: Lechoslaw Ratajczak for A349093, @JeremyDevs for the registered
statement, @follperson for the fundamental-solution branch, and
@perturbedmuffin (PR 133326) for the three private nonprime-product lemmas
reproduced below.
-/
namespace OMA.R_oeis_a349093_R1_H3_R1_H2_R1

theorem split_coprime {A B D t : ℕ} (hp : D ≠ 0) (cop : A.Coprime B)
    (eqn : A*B=D*t^2) :
    ∃ a b r s : ℕ, D=a*b ∧ A=a*r^2 ∧ B=b*s^2 ∧ t=r*s := by
  obtain ⟨a,b,⟨U,hU⟩,⟨V,hV⟩,hd⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show D ∣ A*B from ⟨t^2,eqn⟩)
  have cop' : U.Coprime V := Nat.Coprime.of_dvd (hU ▸ dvd_mul_left _ _)
    (hV ▸ dvd_mul_left _ _) cop
  have eq' : U*V=t^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp)
    calc D*(U*V) = A*B := by rw [hd,hU,hV];ring
         _ = _ := eqn
  obtain ⟨r,hr⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop') eq'
  obtain ⟨s,hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop'.symm)
    ((Nat.mul_comm V U).trans eq')
  refine ⟨a,b,r,s,hd,by rwa [hr] at hU,by rwa [hs] at hV,?_⟩
  have hh : (r*s)^2=t^2 := by rw [mul_pow,← hr,← hs,eq']
  exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hh.symm

open OMA.S_oeis_a349093
open scoped BigOperators
private theorem nonprime_product_mul_primorial (m : ℕ) : P m * primorial m = m.factorial := by
  have hfilter : (Finset.range (m + 1)).filter Nat.Prime = (Finset.Icc 1 m).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hpm, hp⟩
      exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
    · rintro ⟨⟨_, hpm⟩, hp⟩
      exact ⟨by omega, hp⟩
  calc
    P m * primorial m = ∏ k ∈ Finset.Icc 1 m, k := by
      rw [P, primorial, hfilter]
      exact Finset.prod_filter_not_mul_prod_filter _ Nat.Prime id
    _ = m.factorial := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_id_eq_factorial]

private theorem nonprime_product_pos (m : ℕ) : 0 < P m := by
  unfold P
  exact Finset.prod_pos fun _ h ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1

private theorem nonprime_product_factorization (m p : ℕ) (hp : p.Prime) :
    (P m).factorization p = m.factorial.factorization p - if p ≤ m then 1 else 0 := by
  have hpval : (primorial m).factorization p = if p ≤ m then 1 else 0 := by
    split_ifs with hpm
    · exact Nat.factorization_eq_one_of_squarefree (squarefree_primorial m) hp
        (hp.dvd_primorial_iff.mpr hpm)
    · exact Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hpm (hp.dvd_primorial_iff.mp h))
  have hv : (P m).factorization p + (primorial m).factorization p = m.factorial.factorization p := by
    rw [← nonprime_product_mul_primorial m,
      Nat.factorization_mul (nonprime_product_pos m).ne' (primorial_ne_zero m), Finsupp.add_apply]
  rw [hpval] at hv
  omega

theorem val_side {a r p : ℕ} (ha : Squarefree a) (hr : 0<r) (hp : p.Prime) :
    (a*r^2).factorization p = 2*r.factorization p + (if p∣a then 1 else 0) := by
  rw [Nat.factorization_mul ha.ne_zero (pow_ne_zero 2 hr.ne'),Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  split_ifs with h
  · rw [Nat.factorization_eq_one_of_squarefree ha hp h];omega
  · rw [Nat.factorization_eq_zero_of_not_dvd h];omega

theorem val_budget {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : p∣m) :
    (P m).factorization p + 1 = (m-1).factorial.factorization p + m.factorization p := by
  rw [nonprime_product_factorization m p hp,if_pos (Nat.le_of_dvd hm hpm)]
  have fm : m.factorial = m*(m-1).factorial := by
    cases m with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  have pos := (hp.dvd_iff_one_le_factorization hm.ne').mp hpm
  rw [fm,Nat.factorization_mul hm.ne' (Nat.factorial_ne_zero _),Finsupp.add_apply]
  omega

theorem local_budget {m a r p : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : p∣m)
    (ha : Squarefree a) (hr : 0<r) (divs : a*r^2∣P m)
    (hit : p^(m-1).factorial.factorization p ∣ a*r^2) :
    ∃ j < m.factorization p, (m-1).factorial.factorization p+j =
      2*r.factorization p + (if p∣a then 1 else 0) := by
  have nz : a*r^2≠0 := mul_ne_zero ha.ne_zero (pow_ne_zero _ hr.ne')
  have lo := (hp.pow_dvd_iff_le_factorization nz).mp hit
  have hi := (Nat.factorization_le_iff_dvd nz (nonprime_product_pos m).ne').mpr divs p
  have eqn := val_side ha hr hp
  have bud := val_budget hm hp hpm
  exact ⟨(a*r^2).factorization p-(m-1).factorial.factorization p, by omega, by omega⟩

theorem single_prime_parity {m a r p : ℕ} (hp : m.factorization p=1)
    (h : ∃ j < m.factorization p, (m-1).factorial.factorization p+j =
      2*r.factorization p + (if p∣a then 1 else 0)) :
    (p∣a ↔ (m-1).factorial.factorization p % 2=1) ∧
    r.factorization p = (m-1).factorial.factorization p / 2 := by
  obtain ⟨j,lt,eqn⟩ := h
  by_cases ha : p∣a <;> simp [ha] at eqn ⊢ <;> omega

theorem residue_tests {a b r s : ℕ} (eqn : a*r^2+1=b*s^2) :
    IsSquare (-(a : ZMod b)) ∧ IsSquare (b : ZMod a) := by
  constructor
  · have castEq := congrArg (fun n : ℕ => (n : ZMod b)) eqn
    push_cast at castEq
    rw [ZMod.natCast_self,zero_mul] at castEq
    refine ⟨(a:ZMod b)*r,?_⟩
    linear_combination -(a : ZMod b)*castEq
  · have castEq := congrArg (fun n : ℕ => (n : ZMod a)) eqn
    push_cast at castEq
    rw [ZMod.natCast_self,zero_mul,zero_add] at castEq
    refine ⟨(b:ZMod a)*s,?_⟩
    linear_combination (b : ZMod a)*castEq

open OMA.S_oeis_a349093

theorem local_iff {m a r p : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : p∣m)
    (ha : Squarefree a) (hr : 0<r) (divs : a*r^2 ∣ P m) :
    p^(m-1).factorial.factorization p ∣ a*r^2 ↔
    ∃ j < m.factorization p, (m-1).factorial.factorization p+j =
      2*r.factorization p + (if p∣a then 1 else 0) := by
  refine ⟨local_budget hm hp hpm ha hr divs,?_⟩
  rintro ⟨j,_,hj⟩
  apply (hp.pow_dvd_iff_le_factorization (mul_ne_zero ha.ne_zero (pow_ne_zero _ hr.ne'))).mpr
  rw [val_side ha hr hp];omega

theorem classify : H2 := by
  intro m A D t hm hA hD sf prod divides
  have cop : A.Coprime (A+1) := by simp
  obtain ⟨a,b,r,s,d,ea,eb,et⟩ := split_coprime (by omega) cop prod
  have hr : 0<r := by by_contra! hz;have := Nat.eq_zero_of_le_zero hz;simp [this] at ea;omega
  have hs : 0<s := by by_contra! hz;have := Nat.eq_zero_of_le_zero hz;simp [this] at eb
  have ca : a*r ∣ A := ⟨r, by rw [ea];ring⟩
  have cb : b*s ∣ A+1 := ⟨s, by rw [eb];ring⟩
  have ⟨resa,resb⟩ := residue_tests (ea ▸ eb)
  refine ⟨a,b,r,s,d,ea,eb,et,hr,hs,Nat.Coprime.of_dvd ca cb cop,resa,resb,?_⟩
  intro p hp pm
  have sfs := Nat.squarefree_mul_iff.mp (d ▸ sf)
  have l : A∣P m := dvd_trans (dvd_mul_right _ _) divides
  have rr : A+1∣P m := dvd_trans (dvd_mul_left _ _) divides
  exact ⟨ea ▸ local_iff hm hp pm sfs.2.1 hr (ea ▸ l),
    eb ▸ local_iff hm hp pm sfs.2.2 hs (eb ▸ rr)⟩

open OMA.S_oeis_a349093

theorem nonsquare_side {b s : ℕ} (sf : Squarefree b) (hb : 1<b) (hs : 0<s) :
    ¬ IsSquare (b*s^2) := by
  intro ⟨v,hv⟩
  obtain ⟨p,hp,divs⟩ := Nat.exists_prime_and_dvd (by omega : b≠1)
  have eqn := val_side sf hs hp
  rw [if_pos divs,hv,← pow_two,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at eqn
  omega

theorem realized {a b r s : ℕ} (hr : 0<r) (hs : 0<s) (ha : 0<a)
    (nb : a*r^2+1=b*s^2)
    (least : ∀ x y : ℕ, 1<x → x^2=1+(a*b)*y^2 → 2*(a*r^2)+1≤x) :
    ∃ u : Pell.Solution₁ ((a*b:ℕ):ℤ), Pell.IsFundamental u ∧
      u.x.toNat=2*(a*r^2)+1 ∧ u.y.toNat=2*(r*s) := by
  let X := 2*(a*r^2)+1
  let Y := 2*(r*s)
  have sol : X^2=1+(a*b)*Y^2 := by
    dsimp [X,Y]
    calc
      _ = 1+4*(a*r^2)*(a*r^2+1) := by ring
      _ = _ := by rw [nb];ring
  have sol' : (X:ℤ)^2=1+((a*b:ℕ):ℤ)*(Y:ℤ)^2 := by exact_mod_cast sol
  let u := Pell.Solution₁.mk (d := ((a*b:ℕ):ℤ)) X Y (by omega)
  have ux : u.x=(X:ℤ) := rfl
  have uy : u.y=(Y:ℤ) := rfl
  have xp : 1<X := by dsimp [X];have := Nat.mul_pos ha (pow_pos hr 2);omega
  have yp : 0<Y := by dsimp [Y];positivity
  refine ⟨u,⟨ux ▸ (by exact_mod_cast xp),uy ▸ (by exact_mod_cast yp),?_⟩,by rw [ux,Int.toNat_natCast],by rw [uy,Int.toNat_natCast]⟩
  intro v vx
  have vnon : 0≤v.x := by omega
  have castEq : (v.x.toNat:ℤ)^2=1+((a*b:ℕ):ℤ)*(v.y.natAbs:ℤ)^2 := by
    rw [Int.toNat_of_nonneg vnon,Int.natCast_natAbs,sq_abs]
    exact v.prop_x
  have natEq : v.x.toNat^2=1+(a*b)*v.y.natAbs^2 := by exact_mod_cast castEq
  have h := least _ _ (by omega) natEq
  change X ≤ v.x.toNat at h
  rw [ux]
  omega

theorem converse (parent : OMA.R_oeis_a349093_R1_H3_R1.H2) : H1 := by
  intro m a b r s hm hd sf mem hr hs hb nextEq _cop _resa _resb big sq least p q hp hq pq pm qm lp rq
  have sfs := Nat.squarefree_mul_iff.mp sf
  obtain ⟨u,hu,hx,hy⟩ := realized hr hs (Nat.pos_of_ne_zero sfs.2.1.ne_zero) nextEq least
  have ns := nonsquare_side sfs.2.2 hb hs
  obtain ⟨j,_,jl⟩ := lp
  obtain ⟨k,_,kr⟩ := rq
  have left : p^(m-1).factorial.factorization p ∣ a*r^2 := by
    apply (hp.pow_dvd_iff_le_factorization (mul_ne_zero sfs.2.1.ne_zero (pow_ne_zero _ hr.ne'))).mpr
    rw [val_side sfs.2.1 hr hp];omega
  have right : q^(m-1).factorial.factorization q ∣ b*s^2 := by
    apply (hq.pow_dvd_iff_le_factorization (mul_ne_zero sfs.2.2.ne_zero (pow_ne_zero _ hs.ne'))).mpr
    rw [val_side sfs.2.2 hs hq];omega
  have no := parent m (a*b) hm hd sf mem u hu
  dsimp only at no
  rw [hx,hy] at no
  have eqhalf : (2*(a*r^2)+1+1)/2=b*s^2 := by omega
  exact no ⟨a*r^2,rfl⟩ ⟨r*s,by omega⟩ big (eqhalf ▸ ns)
    (by simpa only [Nat.mul_div_cancel_left _ (by decide : 0<2)] using sq)
    p q hp hq pq pm qm
    (by simpa only [Nat.add_sub_cancel] using Nat.mul_dvd_mul_left 2 left)
    (by convert Nat.mul_dvd_mul_left 2 right using 1; omega)

theorem canonical_split {A D a b r s : ℕ} (hd : D=a*b) (ha : A=a*r^2)
    (hb : A+1=b*s^2) (ra : 0<a) (rb : 0<b) :
    D.gcd A=a ∧ D.gcd (A+1)=b ∧ (A/a).sqrt=r ∧ ((A+1)/b).sqrt=s := by
  have cop : A.Coprime (A+1) := by simp
  have left := Nat.Coprime.of_dvd (ha ▸ dvd_mul_left (r^2) a)
    (hb ▸ dvd_mul_right b (s^2)) cop
  have right := Nat.Coprime.of_dvd (ha ▸ dvd_mul_right a (r^2))
    (hb ▸ dvd_mul_left (s^2) b) cop
  refine ⟨?_,?_,?_,?_⟩
  · rw [hd,ha,Nat.gcd_mul_left,left.symm.gcd_eq_one,Nat.mul_one]
  · rw [hd,hb,mul_comm a b,Nat.gcd_mul_left,right.gcd_eq_one,Nat.mul_one]
  · rw [ha,Nat.mul_div_cancel_left _ ra,Nat.sqrt_eq']
  · rw [hb,Nat.mul_div_cancel_left _ rb,Nat.sqrt_eq']

theorem branch_iff : H1 ↔ OMA.R_oeis_a349093_R1_H3_R1.H2 :=
  ⟨fun h => main h classify,converse⟩

end OMA.R_oeis_a349093_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a349093_R1_H3_R1_H2_R1.H2 := OMA.R_oeis_a349093_R1_H3_R1_H2_R1.classify
