import OMAReductions.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R2_H2_R1
import Mathlib

/-!
# The second binomial diagonal and the opposite edge

For a modulus d>1, the quotient at the first positive hit d∣m(m+1)
misses m exactly when d is not a prime power. Choose coprime factors
and complementary mixed CRT solutions to get the strict bound 2m<d.
For n≥3 apply this to n!, which has prime divisors 2 and 3, and
transfer the quotient unchanged to the second binomial diagonal.

The upper diagonal k=n−1 always passes. At distance j≥2 with
(j+1)!∣n+1 the first hit is j+2 and the quotient is (n+1)/(j+1)!.
In particular n≡23 mod 24 cannot pass all diagonals. The remaining
equivalence restricts attention to interior rows and permissible n.

The first-hit definitions and lemmas come from the parent reduction
R2. The rising-factorial and binomial identities are from mathlib.
-/
namespace OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R2_H2_R1

open Nat

theorem coprime_factors {d : ℕ} (hd : 1<d) (h : ¬IsPrimePow d) :
    ∃ a b : ℕ, 1<a ∧ 1<b ∧ a.Coprime b ∧ a*b=d := by
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  have comp := Nat.ordCompl_pos p (by omega : d≠0)
  have proj := Nat.ordProj_pos d p
  have pp := Nat.le_of_dvd proj (Nat.dvd_ordProj_of_dvd (by omega : d≠0) hp hpd)
  have neq : ordCompl[p] d ≠ 1 :=
    fun e => h ((exists_ordCompl_eq_one_iff_isPrimePow (by omega)).mpr ⟨p,hp,e⟩)
  exact ⟨_,_,lt_of_lt_of_le hp.one_lt pp,by omega,
    (Nat.coprime_ordCompl hp (by omega : d≠0)).pow_left _,Nat.ordProj_mul_ordCompl_eq_self d p⟩

theorem short_hit {a b : ℕ} (ha : 1<a) (hb : 1<b) (cop : a.Coprime b) :
    ∃ m : ℕ, 0 < m ∧ 2*m<a*b ∧ a*b∣m*(m+1) := by
  let x := (Nat.chineseRemainder cop 0 (b-1)).val
  have xa : a∣x := Nat.modEq_zero_iff_dvd.mp (Nat.chineseRemainder cop 0 (b-1)).property.1
  have xb : b∣x+1 := by
    have h := (Nat.chineseRemainder cop 0 (b-1)).property.2.add_right 1
    change Nat.ModEq b (x+1) (b-1+1) at h
    rw [show b-1+1=b by omega] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl b)))
  have lt : x<a*b := Nat.chineseRemainder_lt_mul cop _ _ (by omega) (by omega)
  have pos : 0<x := by
    by_contra! h
    have : x=0 := by omega
    rw [this,zero_add] at xb
    have := Nat.le_of_dvd (by decide : 0<1) xb
    omega
  have xlt : x+1<a*b := by
    by_contra! h
    have e : x+1=a*b := by omega
    have ax : a∣x+1 := e ▸ dvd_mul_right _ _
    have one : a∣1 := (Nat.dvd_add_right xa).mp ax
    have := Nat.le_of_dvd (by decide : 0<1) one
    omega
  let y := a*b-(x+1)
  have yp : 0<y := by dsimp [y];omega
  have yb : b∣y := Nat.dvd_sub (dvd_mul_left _ _) xb
  have ya : a∣y+1 := by
    rw [show y+1=a*b-x by dsimp [y];omega]
    exact Nat.dvd_sub (dvd_mul_right _ _) xa
  by_cases small : 2*x<a*b
  · exact ⟨x,pos,small,Nat.mul_dvd_mul xa xb⟩
  · exact ⟨y,yp,by dsimp [y];omega,by simpa only [Nat.mul_comm b a] using Nat.mul_dvd_mul yb ya⟩

theorem interior_iff {d : ℕ} (hd : 1<d) :
    (∃ m : ℕ, 0 < m ∧ m+1<d ∧ d∣m*(m+1)) ↔ ¬IsPrimePow d := by
  constructor
  · rintro ⟨m,hm,lt,dvs⟩ hpp
    have cop : m.Coprime (m+1) := by simp
    rcases (cop.isPrimePow_dvd_mul hpp).mp dvs with h|h
    · have := Nat.le_of_dvd hm h;omega
    · have := Nat.le_of_dvd (by omega : 0 < m+1) h;omega
  · intro h
    obtain ⟨a,b,ha,hb,cop,rfl⟩ := coprime_factors hd h
    obtain ⟨m,hm,lt,dvs⟩ := short_hit ha hb cop
    exact ⟨m,hm,by omega,dvs⟩

open Nat Erdos394
open OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R2

theorem asc_two (u : ℕ) : u.ascFactorial 2 = u*(u+1) := by
  simp [ascFactorial_succ];ring

theorem prime_power_gap {d : ℕ} (hd : 1<d) :
    (∃ q : ℕ, (t 2 d)*(t 2 d+1)=d*q ∧ ¬t 2 d∣q) ↔ ¬IsPrimePow d := by
  let m := t 2 d
  obtain ⟨mp,dvs⟩ := first_hit (show 0<d by omega) (by decide : 0<2)
  change 0 < m at mp
  rw [asc_two] at dvs
  change d ∣ m*(m+1) at dvs
  have earlier' (u : ℕ) (up : 0<u) (hit : d ∣ u*(u+1)) : m≤u := by
    exact earlier up ⟨hit.choose,by rw [asc_two];exact hit.choose_spec⟩
  constructor
  · rintro ⟨q,hq,miss⟩
    change m*(m+1)=d*q at hq
    change ¬m∣q at miss
    apply (interior_iff hd).mp
    have eh : 0<d-1 := by omega
    have le := earlier' (d-1) eh (by rw [Nat.sub_add_cancel (by omega : 1≤d)];exact dvd_mul_left _ _)
    refine ⟨m,mp,?_,dvs⟩
    by_contra! large
    have eqn : m+1=d := by omega
    have qq : m=q := by
      apply Nat.eq_of_mul_eq_mul_left (show 0<d by omega)
      rw [← hq,eqn,mul_comm]
    exact miss (qq ▸ dvd_refl _)
  · intro hn
    obtain ⟨a,b,ha,hb,cp,eqn⟩ := coprime_factors hd hn
    obtain ⟨v,vp,half,hit⟩ := short_hit ha hb cp
    rw [eqn] at hit half
    have le := earlier' v vp hit
    obtain ⟨q,hq⟩ := dvs
    refine ⟨q,hq,?_⟩
    change ¬m∣q
    rintro ⟨w,hw⟩
    have dvd : d∣m+1 := ⟨w,by
      apply Nat.eq_of_mul_eq_mul_left mp
      rw [hq,hw];ring⟩
    have := Nat.le_of_dvd (by omega : 0 < m+1) dvd
    omega

theorem half_bound {d : ℕ} (hd : 1<d) (hn : ¬IsPrimePow d) : 2*t 2 d<d := by
  obtain ⟨a,b,ha,hb,cp,eqn⟩ := coprime_factors hd hn
  obtain ⟨v,vp,half,hit⟩ := short_hit ha hb cp
  rw [eqn] at hit half
  have le := earlier (k := 2) vp (show d∣v.ascFactorial 2 by rwa [asc_two])
  omega

theorem factorial_not_prime_power {n : ℕ} (hn : 3≤n) : ¬IsPrimePow n.factorial := by
  intro h
  obtain ⟨p,_,unique⟩ := isPrimePow_iff_unique_prime_dvd.mp h
  have h2 := unique 2 ⟨Nat.prime_two,Nat.dvd_factorial (by decide) (by omega)⟩
  have h3 := unique 3 ⟨Nat.prime_three,Nat.dvd_factorial (by decide) hn⟩
  omega

theorem binomial_two {d m q : ℕ} (even : 2∣d) :
    (m+2-1).choose 2=(d/2)*q ↔ m*(m+1)=d*q := by
  have lin := (asc_two m).symm.trans (ascFactorial_eq_factorial_mul_choose' m 2)
  change m*(m+1)=2*((m+2-1).choose 2) at lin
  have dd := Nat.mul_div_cancel' even
  constructor
  · intro h
    rw [lin,h,← Nat.mul_assoc,dd]
  · intro h
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    rw [← lin,h,← Nat.mul_assoc,dd]

theorem factorial_two : H2 := by
  intro n hn
  have even : 2∣n.factorial := Nat.dvd_factorial (by decide) (by omega)
  have hd := Nat.le_of_dvd (Nat.factorial_pos n) even
  have hn' := factorial_not_prime_power hn
  obtain ⟨q,eqn,miss⟩ := (prime_power_gap (show 1<n.factorial by omega)).mpr hn'
  obtain ⟨hm,_⟩ := first_hit (Nat.factorial_pos n) (by decide : 0<2)
  refine ⟨_,q,hm,half_bound (by omega) hn',(binomial_two even).mpr eqn,?_,miss⟩
  rintro u up lt ⟨v,hv⟩
  have h := earlier (k := 2) up (show n.factorial ∣ u.ascFactorial 2 from
    ⟨v,by rw [asc_two];exact (binomial_two even).mp hv⟩)
  omega

open Nat

/-- The predicate on one normalized diagonal in the parent statement. -/
def passes (n k : ℕ) : Prop :=
  ∃ m q : ℕ, 0 < m ∧ (m+k-1).choose k=(n.factorial/k.factorial)*q ∧
    (∀ u : ℕ, 0<u → u < m → ¬n.factorial/k.factorial∣(u+k-1).choose k) ∧ ¬m∣q

/-- Quotient-preserving factorial/choose identity used on the boundary rows. -/
theorem normalized {n k m q : ℕ} (kn : k≤n) :
    (m+k-1).choose k=(n.factorial/k.factorial)*q ↔ m.ascFactorial k=n.factorial*q := by
  have e := Nat.mul_div_cancel' (Nat.factorial_dvd_factorial kn)
  rw [Nat.ascFactorial_eq_factorial_mul_choose']
  constructor
  · intro h;rw [h,← Nat.mul_assoc,e]
  · intro h
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k)
    rw [← Nat.mul_assoc,e];exact h

theorem passes_of_first {n k m q : ℕ} (kn : k≤n) (mp : 0 < m)
    (eqn : m.ascFactorial k=n.factorial*q)
    (first : ∀ u : ℕ, 0<u → u < m → ¬n.factorial∣u.ascFactorial k) :
    passes n k ↔ ¬m∣q := by
  have iffhit {u : ℕ} : n.factorial/k.factorial∣(u+k-1).choose k ↔ n.factorial∣u.ascFactorial k :=
    ⟨fun ⟨z,h⟩ => ⟨z,(normalized kn).mp h⟩,fun ⟨z,h⟩ => ⟨z,(normalized kn).mpr h⟩⟩
  constructor
  · rintro ⟨v,w,vp,ve,earlier,miss⟩
    have ve' := (normalized kn).mp ve
    have me : m=v := by
      apply le_antisymm
      · by_contra! small;exact first v vp small ⟨w,ve'⟩
      · by_contra! small;exact earlier m mp small (iffhit.mpr ⟨q,eqn⟩)
    subst v
    have qe : q=w := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) (eqn.symm.trans ve')
    exact qe ▸ miss
  · intro miss
    exact ⟨m,q,mp,(normalized kn).mpr eqn,fun u hu lt dv => first u hu lt (iffhit.mp dv),miss⟩

theorem asc_mono {a b : ℕ} (ab : a≤b) (k : ℕ) : a.ascFactorial k≤b.ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.ascFactorial_succ,Nat.ascFactorial_succ];exact Nat.mul_le_mul (by omega) ih

theorem asc_pos {u : ℕ} (up : 0<u) (k : ℕ) : 0<u.ascFactorial k := by
  cases u with
  | zero => omega
  | succ u => exact Nat.ascFactorial_pos u k

theorem upper_edge {k : ℕ} (kp : 0<k) : passes (k+1) k := by
  have f1 := Nat.factorial_mul_ascFactorial 0 k
  have f2 := Nat.factorial_mul_ascFactorial 1 k
  change 1*Nat.ascFactorial 1 k=(0+k).factorial at f1
  change 1*Nat.ascFactorial 2 k=(1+k).factorial at f2
  have h1 : Nat.ascFactorial 1 k=k.factorial := by simp
  have h2 : Nat.ascFactorial 2 k=(k+1).factorial*1 := by simpa [Nat.add_comm] using f2
  apply (passes_of_first (by omega) (by decide : 0<2) h2 ?_).mpr (by decide)
  intro u up lt dvs
  have u1 : u=1 := by omega
  rw [u1,h1] at dvs
  have le := Nat.le_of_dvd (Nat.factorial_pos k) dvs
  rw [Nat.factorial_succ] at le
  nlinarith [Nat.factorial_pos k]

/-- At distance j≥2 from the top, the first possible offset after j+1 works
precisely in the divisible case tested here. The quotient is unchanged. -/
theorem near_top {j k n q : ℕ} (hj : 2≤j) (nj : n=j+k)
    (divided : n+1=(j+1).factorial*q) : passes n k ↔ ¬(j+2)∣q := by
  have lo := Nat.factorial_mul_ascFactorial j k
  rw [← nj] at lo
  have jf : 2≤j.factorial := Nat.le_of_dvd (Nat.factorial_pos j) (Nat.dvd_factorial (by decide) hj)
  have small : (j+1).ascFactorial k < n.factorial := by
    have pos := Nat.ascFactorial_pos j k
    rw [← lo];nlinarith
  have hi := Nat.factorial_mul_ascFactorial (j+1) k
  rw [show j+1+k=n+1 by omega,Nat.factorial_succ n,divided] at hi
  have hit : (j+2).ascFactorial k=n.factorial*q := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (j+1))
    calc _ = ((j+1).factorial*q)*n.factorial := hi
         _ = _ := by ring
  apply passes_of_first (by omega) (by omega) hit
  intro u up lt dv
  have le := Nat.le_of_dvd (asc_pos up _) dv
  have bound := asc_mono (show u≤j+1 by omega) k
  omega

theorem obstruction_24 {n : ℕ} (hn : 4≤n) (bad : 24∣n+1) : ¬passes n (n-2) := by
  obtain ⟨z,hz⟩ := bad
  have qv : n+1=(2+1).factorial*(4*z) := by norm_num;omega
  exact fun pass => (near_top (by decide : 2≤2) (by omega : n=2+(n-2)) qv).mp pass ⟨z,rfl⟩

theorem remaining_iff : H1 ↔ ∀ N : ℕ, ∃ n ≥ N, ¬24∣n+1 ∧
    ∀ k : ℕ, 3≤k → k+1<n → passes n k := by
  constructor
  · intro h N
    obtain ⟨n,large,rows⟩ := h (max N 5)
    have nN : N≤n := le_trans (le_max_left _ _) large
    have five : 5≤n := le_trans (le_max_right _ _) large
    refine ⟨n,nN,?_,fun k hk hkn => rows k hk (by omega)⟩
    intro bad
    exact obstruction_24 (by omega) bad (rows (n-2) (by omega) (by omega))
  · intro h N
    obtain ⟨n,nN,_,rows⟩ := h N
    refine ⟨n,nN,?_⟩
    intro k hk kn
    by_cases top : n=k+1
    · subst n;exact upper_edge (by omega)
    · exact rows k hk (by omega)

end OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R2_H2_R1.H2 := OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R2_H2_R1.factorial_two
