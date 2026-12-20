import OMAReductions.R_oeis_a190786_R1_H2_R3

/-!
# Reconstruction by a single cofactor

The Euclidean remainder gives an exact test for every full deletion.
The proof also gives a cofactor size bound and uniqueness of completion.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a190786_R1_H2_R3
open ArithmeticFunction Finset

theorem geom_recurrence (p e : ℕ) : 1+p*(∑ i ∈ range e, p^i) =
    p^e+(∑ i ∈ range e, p^i) := by
  induction e with
  | zero => simp
  | succ e ih => rw [sum_range_succ,pow_succ]; nlinarith only [ih]

theorem geom_short {p e : ℕ} (he : 2≤e) : 1+p ≤ ∑ i ∈ range e, p^i := by
  calc
    1+p = ∑ i ∈ range 2, p^i := by simp [sum_range_succ]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono he) (by intros; positivity)

/-- The original balance is equivalent to a positive Euclidean remainder
identity. The e terms in S stop at p^(e−1). -/
theorem remainder_balance {A B p e : ℕ} (ha : 1<A) (hp : 3≤p) (he : 2≤e) :
    let D := 3*A-2*B
    let S := ∑ i ∈ range e, p^i
    2*B*(p^e+S)=3*(A*p^e+1) ↔
      0<D ∧ (3*A)/D=p ∧ 0<(3*A)%D ∧ ((3*A)%D)*S=D+3 := by
  intro D S
  have gs : 1+p*S=p^e+S := geom_recurrence p e
  have minS : 1+p≤S := geom_short he
  have sufficeD (hd : 0<D) : 2*B+D=3*A := by dsimp [D] at *; omega
  have basic (hd : 0<D) : 2*B*(p^e+S)=3*(A*p^e+1) ↔
      3*A*S=D*(p*S+1)+3 := by
    have one := congrArg (fun k : ℕ => k*(1+p*S)) (sufficeD hd)
    have two := congrArg (fun k : ℕ => 3*A*k) gs

    rw [←gs]
    constructor <;> intro eq <;> nlinarith only [one,two,eq]
  constructor
  · intro balance
    have dpos : 0<D := by
      by_contra! nz
      have large : 3*A≤2*B := by dsimp [D] at nz; omega
      have low := Nat.mul_le_mul_right (p^e+S) large
      nlinarith only [balance,low,Nat.mul_le_mul ha.le (show 4≤S by omega)]
    have key := (basic dpos).mp balance
    have gap : D*p<3*A := by
      by_contra! le
      have wrong := Nat.mul_le_mul_right S le
      nlinarith only [wrong,key]
    let R := 3*A-D*p
    have decomp : 3*A=D*p+R := by dsimp [R]; omega
    have positive : 0<R := by dsimp [R]; omega
    have exactR : R*S=D+3 := by nlinarith only [key,congrArg (fun k : ℕ => k*S) decomp]
    have small : R<D := by
      by_contra! wrong
      have low := Nat.mul_le_mul wrong (show 4≤S by omega)
      have done : D=1 := by nlinarith only [low,exactR,dpos]
      have rough := Nat.mul_le_mul (show 1≤R by omega) minS
      have p3 : p=3 := by nlinarith only [rough,exactR,done,hp]
      have r1 : R=1 := by nlinarith only [Nat.mul_le_mul_left R (show 4≤S by omega),exactR,done,positive]
      rw [p3,done,r1] at decomp
      omega
    have dcalc : (3*A)/D=p := by
      rw [decomp,Nat.mul_add_div dpos,Nat.div_eq_of_lt small]; omega
    have rcalc : (3*A)%D=R := by rw [decomp,Nat.mul_add_mod,Nat.mod_eq_of_lt small]
    exact ⟨dpos,dcalc,rcalc ▸ positive,rcalc ▸ exactR⟩
  · rintro ⟨dpos,div,_,key⟩
    apply (basic dpos).mpr
    have decomp := Nat.mod_add_div (3*A) D
    rw [div] at decomp
    nlinarith only [key,congrArg (fun k : ℕ => k*S) decomp]

theorem geom_from_power {p : ℕ} (hp : 1≤p) (e : ℕ) :
    1+(p-1)*(∑ i ∈ range e, p^i)=p^e := by
  have eq := geom_recurrence p e
  have back : p-1+1=p := by omega
  nlinarith only [eq,congrArg (fun z : ℕ => z*(∑ i ∈ range e,p^i)) back]

/-- Even lengths of a geometric sum are divisible by p+1. -/
theorem pair_dvd (p k : ℕ) : p+1 ∣ ∑ i ∈ range (2*k), p^i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,sum_range_succ,sum_range_succ,add_assoc,pow_succ p (2*k)]
    have pair : p^(2*k)+p^(2*k)*p=(p+1)*p^(2*k) := by ring
    rw [pair]; exact dvd_add ih (dvd_mul_right ..)

/-- Reversal as well as necessity: the quotient, remainder and single power
test recover the exact divisor-sum balance. -/
theorem reconstruction : H2 := by
  intro A p e ha prime oddp cop e2 ee D R C
  let S := ∑ i ∈ range e, p^i
  have three : 3≤p := by have := Nat.odd_iff.mp oddp; have := prime.two_le; omega
  have sig : sigma 1 (A*p^e) = sigma 1 A*(p^e+S) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right e),sigma_one_apply_prime_pow prime,
      sum_range_succ,add_comm S]
  have bal := remainder_balance (B:=sigma 1 A) ha three e2
  change 2*sigma 1 A*(p^e+S)=3*(A*p^e+1) ↔
    0<D ∧ (3*A)/D=p ∧ 0<R ∧ R*S=D+3 at bal
  have gs : 1+(p-1)*S=p^e := geom_from_power prime.one_lt.le e
  rw [sig]
  constructor
  · intro orig
    obtain ⟨hd,hp,hr,hR⟩ := bal.mp (by nlinarith only [orig])
    have dvd : R ∣ D+3 := ⟨S,hR.symm⟩
    have quot : (D+3)/R=S := by rw [←hR,Nat.mul_div_cancel_left _ hr]
    have dsum : 2*sigma 1 A+D=3*A := by dsimp [D] at hd ⊢; omega
    have decomp := Nat.mod_add_div (3*A) D
    rw [hp] at decomp
    change R+D*p=3*A at decomp
    have ro : Even R := by
      apply Nat.even_iff.mpr
      obtain ⟨s,es⟩ := oddp
      rw [es] at decomp
      have fact : D*(2*s+1)=2*(D*s)+D := by ring
      rw [fact] at decomp
      omega
    obtain ⟨j,hj⟩ := ee
    have ej : e=2*j := by omega
    have paired : p+1 ∣ S := by dsimp [S]; rw [ej]; exact pair_dvd p j
    have both : 2*(p+1) ∣ D+3 := hR ▸ Nat.mul_dvd_mul (even_iff_two_dvd.mp ro) paired
    have cost := Nat.mul_le_mul_left R (geom_short (p:=p) e2)
    have short : R*(p+1)≤D+3 := by rw [←hR]; simpa only [Nat.add_comm 1 p] using cost
    refine ⟨hd,hp,hr,dvd,both,short,?_⟩
    dsimp [C]; rw [quot,gs]
  · rintro ⟨hd,hp,hr,dvd,_,_,power⟩
    have u : (D+3)/R=S := by
      change 1+(p-1)*((D+3)/R)=p^e at power
      have prod : (p-1)*((D+3)/R)=(p-1)*S := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) prod
    have exactR := Nat.mul_div_cancel' dvd
    rw [u] at exactR
    have out := bal.mpr ⟨hd,hp,hr,exactR⟩
    nlinarith only [out]

/-- In particular a cofactor determines at most one admissible completion,
even before choosing which prime factor to delete. -/
theorem completion_unique (A p q e f : ℕ) (ha : 1<A)
    (pp : p.Prime) (op : Odd p) (cp : A.Coprime p) (pe : 2≤e) (ev : Even e)
    (qp : q.Prime) (oq : Odd q) (cq : A.Coprime q) (qf : 2≤f) (fv : Even f)
    (left : 2*sigma 1 (A*p^e)=3*(A*p^e+1))
    (right : 2*sigma 1 (A*q^f)=3*(A*q^f+1)) : p=q ∧ e=f := by
  obtain ⟨_,pval,_,_,_,_,pc⟩ := (reconstruction A p e ha pp op cp pe ev).mp left
  obtain ⟨_,qval,_,_,_,_,qc⟩ := (reconstruction A q f ha qp oq cq qf fv).mp right
  have eq := pval.symm.trans qval
  refine ⟨eq,?_⟩
  rw [←eq] at qc
  have poweq := pc.symm.trans qc
  have leq := congrArg (Nat.log p) poweq
  simpa only [Nat.log_pow pp.one_lt] using leq

theorem proper_sigma {A : ℕ} (ha : 1<A) : A+1≤ sigma 1 A := by
  rw [sigma_one_apply]
  have nonzero : A≠0 := by omega
  have small : ({1,A} : Finset ℕ) ⊆ A.divisors := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Nat.one_mem_divisors.mpr nonzero
    · exact Nat.mem_divisors_self _ nonzero
  have count := Finset.sum_le_sum_of_subset_of_nonneg (f:=id) small (by intros; positivity)
  simpa [show (1:ℕ)≠A by omega,Nat.add_comm] using count

/-- A stronger size bound than p^(e−1)<A follows from the even remainder.
The geometric factor also divides 3(A+p), with quotient exactly R. -/
theorem completion_bounds {A p e : ℕ} (ha : 1<A) (prime : p.Prime) (odd : Odd p)
    (cop : A.Coprime p) (he : 2≤e) (ev : Even e)
    (balance : 2*sigma 1 (A*p^e)=3*(A*p^e+1)) :
    let D := 3*A-2*sigma 1 A
    let R := (3*A)%D
    2*p^(e-1)<A ∧ R*sigma 1 (p^e)=3*(A+p) := by
  intro D R
  obtain ⟨hd,quo,hr,dvd,_,_,power⟩ := (reconstruction A p e ha prime odd cop he ev).mp balance
  change 0<D at hd
  change (3*A)/D=p at quo
  change 0<R at hr
  change R ∣ D+3 at dvd
  let S := ∑ i ∈ range e, p^i
  have gs : 1+p*S=p^e+S := geom_recurrence p e
  have poweq : 1+(p-1)*S=p^e := geom_from_power prime.one_lt.le e
  change 1+(p-1)*((D+3)/R)=p^e at power
  have cancel : (p-1)*((D+3)/R)=(p-1)*S := by omega
  have div := Nat.eq_of_mul_eq_mul_left (by have := prime.two_le; omega) cancel
  have exactR := Nat.mul_div_cancel' dvd
  rw [div] at exactR
  have dsum : 2*sigma 1 A+D=3*A := by dsimp [D] at hd ⊢; omega
  have decomp := Nat.mod_add_div (3*A) D
  rw [quo] at decomp
  change R+D*p=3*A at decomp
  have re : R%2=0 := by
    obtain ⟨s,eq⟩ := odd
    rw [eq,show D*(2*s+1)=2*(D*s)+D by ring] at decomp
    omega
  constructor
  · have r2 : 2≤R := by omega
    have two := (Nat.mul_le_mul_right S r2).trans exactR.le
    have lower : 1+p^(e-1)≤S := by
      let f := e-1
      have top : e=f+1 := by dsimp [f]; omega
      change 1+p^f≤∑ i ∈ range e, p^i
      conv_rhs => rw [top,sum_range_succ]
      have one : 1≤∑ i ∈ range f, p^i := by
        have := Finset.single_le_sum (f:=fun i : ℕ => p^i) (s:=range f)
          (fun i _ => Nat.zero_le _) (show 0∈range f by simp [f]; omega)
        simpa using this
      omega
    have minB := proper_sigma ha
    omega
  · rw [sigma_one_apply_prime_pow prime,sum_range_succ]
    change R*(S+p^e)=3*(A+p)
    nlinarith only [congrArg (fun k : ℕ => R*k) gs,congrArg (fun k : ℕ => p*k) exactR,decomp]

end OMA.R_oeis_a190786_R1_H2_R3

theorem OMA.solution : OMA.R_oeis_a190786_R1_H2_R3.H2 := OMA.R_oeis_a190786_R1_H2_R3.reconstruction
