import OMAReductions.R_Erdos891_erdos_891_R2_H2_R2

/-! # Sliding multiplicative witnesses in primorial-length intervals

The previous agent note observed that a witness produced by a single prime
dilation can already contain that prime. Here absence of any larger prime count
forces radical divisibility, simultaneously on every admissible sliding subinterval.
-/
namespace PrimorialWindows
open Nat Finset Filter
open scoped ArithmeticFunction.omega

private lemma count (n : ℕ) : ω n=n.primeFactors.card := by
  change n.primeFactorsList.dedup.length=n.primeFactorsList.toFinset.card
  rw [List.card_toFinset]

private lemma multiple {x d : ℕ} (xp : 0<x) (dp : 0<d) :
    ∃ t : ℕ, x≤d*t ∧ d*t<x+d := by
  refine ⟨(x-1)/d+1,?_,?_⟩
  · have h := Nat.lt_mul_div_succ (x-1) dp
    omega
  · have h := Nat.div_mul_le_self (x-1) d
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm d ((x-1)/d)]
    omega

private lemma uniqueMultiple {n L t z : ℕ} (lp : 0<L) (lo : n≤L*t) (hi : L*t<n+L)
    (mem : z∈Ico n (n+L)) (dv : L ∣ z) : z=L*t := by
  obtain ⟨a,rfl⟩ := dv
  obtain ⟨lower,upper⟩ := Finset.mem_Ico.mp mem
  by_cases eq : a=t
  · rw [eq]
  by_cases lt : a<t
  · have z := Nat.mul_le_mul_left L (show a+1≤t by omega)
    rw [Nat.mul_add,Nat.mul_one] at z
    omega
  · have z := Nat.mul_le_mul_left L (show t+1≤a by omega)
    rw [Nat.mul_add,Nat.mul_one] at z
    omega

private lemma saturated {k d j : ℕ} (dp : 0<d) (jp : 0<j)
    (many : k<ω j) (cap : ω (d*j)≤k+1) :
    ω j=k+1 ∧ ω (d*j)=k+1 ∧ d*(∏ r ∈ d.primeFactors, r) ∣ d*j := by
  have mp := Nat.mul_pos dp jp
  have sub := Nat.primeFactors_mono (dvd_mul_left j d) mp.ne'
  have le := Finset.card_le_card sub
  have equal : j.primeFactors=(d*j).primeFactors :=
    Finset.eq_of_subset_of_card_le sub (by rw [←count,←count];omega)
  have sub' := Nat.primeFactors_mono (dvd_mul_right d j) mp.ne'
  rw [←equal] at sub'
  have div : (∏ r ∈ d.primeFactors, r) ∣ j := (Nat.prod_primeFactors_dvd_iff jp.ne').mpr sub'
  rw [←count,←count] at le
  exact ⟨by omega,by omega,Nat.mul_dvd_mul_left d div⟩

theorem structureWindows : OMA.R_Erdos891_erdos_891_R2_H2_R2.H2 := by
  intro k _ prev
  let P := ∏ i ∈ range k, i.nth Nat.Prime
  let q := k.nth Nat.Prime
  let L := P*q
  let primes := (range (k+1)).image (Nat.nth Nat.Prime)
  have pp : 0<P := Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
  have qp : 0<q := (Nat.prime_nth_prime k).pos
  have lp : 0<L := Nat.mul_pos pp qp
  obtain ⟨N,allN⟩ := eventually_atTop.1 prev
  filter_upwards [eventually_ge_atTop (N*q+1)] with n large
  intro bad
  have np : 0<n := by omega
  obtain ⟨t,lo,hi⟩ := multiple np lp
  have cp : 0<L*t := by omega
  have memC : L*t ∈ Ico n (n+L) := mem_Ico.mpr ⟨lo,hi⟩
  have cap : ω (L*t) ≤ k+1 := bad _ memC
  have inj : Function.Injective (Nat.nth Nat.Prime) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  have size : primes.card=k+1 := by simp [primes,Finset.card_image_of_injective _ inj]
  have sub : primes ⊆ (L*t).primeFactors := by
    intro p pm
    obtain ⟨i,ii,rfl⟩ := mem_image.mp pm
    have div : i.nth Nat.Prime ∣ L := by
      change i.nth Nat.Prime ∣ (∏ j ∈ range k, j.nth Nat.Prime)*k.nth Nat.Prime
      rw [←Finset.prod_range_succ]
      exact Finset.dvd_prod_of_mem _ ii
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_nth_prime i,div.trans (dvd_mul_right L t),cp.ne'⟩
  have eq : primes=(L*t).primeFactors :=
    Finset.eq_of_subset_of_card_le sub (by rw [←count,size];exact cap)
  have smooth := Nat.primeFactors_mono (dvd_mul_left t L) cp.ne'
  rw [←eq] at smooth
  refine ⟨t,L*t-n,(show n+(L*t-n)=L*t by omega),(show L*t-n<L by omega),smooth,eq.symm,fun z mem dv => uniqueMultiple lp lo hi mem dv,?_⟩
  intro d dp dq h fits
  have ap : 0<n+h := by omega
  obtain ⟨a,start,last⟩ := multiple ap dp
  have dN : d*N≤N*q := by rw [Nat.mul_comm d N];exact Nat.mul_le_mul_left N dq
  have ge : N≤a := Nat.le_of_mul_le_mul_left (show d*N≤d*a by omega) dp
  obtain ⟨j,mj,many⟩ := allN a ge
  obtain ⟨aj,endj⟩ := Finset.mem_Ico.mp mj
  change j<a+P at endj
  have low := Nat.mul_le_mul_left d aj
  have top := Nat.mul_le_mul_left d (show j+1≤a+P by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at top
  have member : d*j ∈ Ico (n+h) (n+h+d*P) := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have whole : d*j ∈ Ico n (n+L) := by
    have := Finset.mem_Ico.mp member
    change h+d*P≤L at fits
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have jp : 0<j := by have := ArithmeticFunction.cardDistinctFactors_pos.mp (show 0<ω j by omega);omega
  exact ⟨j,member,saturated dp jp many (bad _ whole)⟩

/-- Specialization to disjoint blocks gives an explicit increasing list of
floor(q/d) different witnesses, each divisible by d times its radical. -/
theorem disjointWitnesses {n P q d k : ℕ}
    (sliding : ∀ h : ℕ, h+d*P≤P*q →
      ∃ j : ℕ, d*j ∈ Ico (n+h) (n+h+d*P) ∧ ω j=k+1 ∧ ω (d*j)=k+1 ∧
        d*(∏ r ∈ d.primeFactors, r) ∣ d*j) :
    ∃ f : Fin (q/d) → ℕ, StrictMono f ∧ ∀ i,
      f i ∈ Ico (n+i.val*(d*P)) (n+(i.val+1)*(d*P)) ∧
      ω (f i)=k+1 ∧ d*(∏ r ∈ d.primeFactors, r) ∣ f i := by
  classical
  have each (i : Fin (q/d)) : ∃ z : ℕ, z ∈ Ico (n+i.val*(d*P)) (n+(i.val+1)*(d*P)) ∧
      ω z=k+1 ∧ d*(∏ r ∈ d.primeFactors, r) ∣ z := by
    have small := Nat.mul_le_mul_right d (show i.val+1≤q/d by have := i.isLt;omega)
    have cap := Nat.div_mul_le_self q d
    have total := Nat.mul_le_mul_right P (small.trans cap)
    have fits : i.val*(d*P)+d*P≤P*q := by nlinarith only [total]
    obtain ⟨j,mem,_,counted,div⟩ := sliding (i.val*(d*P)) fits
    exact ⟨d*j,by simpa [Nat.add_mul,Nat.add_assoc] using mem,counted,div⟩
  choose f hf using each
  refine ⟨f,?_,hf⟩
  intro i j ij
  have hi := (Finset.mem_Ico.mp (hf i).1).2
  have hj := (Finset.mem_Ico.mp (hf j).1).1
  have le := Nat.mul_le_mul_right (d*P) (show i.val+1≤j.val from ij)
  omega


/-- Count all (d,m) incidences. Different dilations may use the same integer,
so each integer is weighted by the number of strengthened divisibilities it meets. -/
theorem incidence {n P q k : ℕ}
    (sliding : ∀ d : ℕ, 0<d → d≤q → ∀ h : ℕ, h+d*P≤P*q →
      ∃ j : ℕ, d*j ∈ Ico (n+h) (n+h+d*P) ∧ ω j=k+1 ∧ ω (d*j)=k+1 ∧
        d*(∏ r ∈ d.primeFactors, r) ∣ d*j) :
    let W := (Ico n (n+P*q)).filter fun m => ω m=k+1
    (∑ d ∈ Icc 1 q, q/d) ≤ ∑ m ∈ W, ((Icc 1 q).filter fun d =>
      d*(∏ r ∈ d.primeFactors, r) ∣ m).card := by
  classical
  let W := (Ico n (n+P*q)).filter fun m => ω m=k+1
  let allowed := fun d m : ℕ => d*(∏ r ∈ d.primeFactors, r) ∣ m
  have left (d : ℕ) (hd : d∈Icc 1 q) : q/d ≤ (W.filter (allowed d)).card := by
    obtain ⟨dp,dq⟩ := mem_Icc.mp hd
    obtain ⟨f,mono,hf⟩ := disjointWitnesses (sliding d dp dq)
    have subset : Finset.univ.image f ⊆ W.filter (allowed d) := by
      intro m mem
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
      obtain ⟨win,exactCount,div⟩ := hf i
      obtain ⟨lo,hi⟩ := mem_Ico.mp win
      have le₁ := Nat.mul_le_mul_right d (show i.val+1≤q/d by have := i.isLt;omega)
      have le₂ := Nat.mul_le_mul_right P (le₁.trans (Nat.div_mul_le_self q d))
      have top : (i.val+1)*(d*P)≤P*q := by nlinarith only [le₂]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,exactCount⟩,div⟩
    simpa [Finset.card_image_of_injective _ mono.injective] using Finset.card_le_card subset
  change (∑ d ∈ Icc 1 q, q/d) ≤ ∑ m ∈ W, ((Icc 1 q).filter fun d => allowed d m).card
  calc
    _ ≤ ∑ d ∈ Icc 1 q, (W.filter (allowed d)).card := Finset.sum_le_sum left
    _ = _ := by simp only [Finset.card_filter]; rw [Finset.sum_comm]


theorem primePowerWitness {r a m : ℕ} (hp : r.Prime) (ha : 0<a)
    (h : r^a*(∏ p ∈ (r^a).primeFactors, p) ∣ m) : r^(a+1) ∣ m := by
  simpa [Nat.primeFactors_pow r ha.ne',hp.primeFactors,pow_succ] using h

/-- The residual follows from the parent since sufficiently large smooth
centers have only large windows at any allowed offset. -/
theorem recover (parent : OMA.R_Erdos891_erdos_891_R2.H2) : OMA.R_Erdos891_erdos_891_R2_H2_R2.H1 := by
  intro k hk prev
  let P := ∏ i ∈ range k, i.nth Nat.Prime
  let q := k.nth Nat.Prime
  let L := P*q
  obtain ⟨N,hN⟩ := eventually_atTop.1 (parent k hk prev)
  have pp : 0<P := Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
  have lp : 0<L := Nat.mul_pos pp (Nat.prime_nth_prime k).pos
  filter_upwards [eventually_ge_atTop (N+L)] with t lower
  intro _ s sl
  dsimp only
  intro _
  change s<L at sl
  have bound : t≤L*t := by simpa using Nat.mul_le_mul_right t (show 1≤L from lp)
  simpa only [L,P,q,Finset.prod_range_succ] using hN (L*t-s) (by omega)

end PrimorialWindows

theorem OMA.solution : OMA.R_Erdos891_erdos_891_R2_H2_R2.H2 := PrimorialWindows.structureWindows
