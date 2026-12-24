import OMAReductions.R_OeisA7918_conjecture2_R1_H1_R2
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The prime-power correction in the strict logarithm-squared gap window

Above the stated cutoff log² p < √p. Consecutive kth powers above p
are separated by more than √p for every k≥2. Assign each proper prime
power in the window a prime divisor ℓ of its exponent. No two different
integers can receive the same ℓ. A term assigned to ℓ has von Mangoldt
weight at most log(p+log²p)/ℓ. The resulting upper bound only uses those
prime exponents for which a qualifying power actually occurs.

The prime-reciprocal sum up to floor(log₂(2p)) and a logarithmic estimate
give two simpler uniform upper bounds. Subtracting the exact weights
log(minFac n) of the proper prime powers instead gives an equivalence.
The required uniform distribution of primes in the strict window is open.

Credit: Thomas Ordowski for OEIS A007918 conjecture 2 and @mbilenko03
for the parent reduction to the strict prime gap at the stated cutoff.
-/
namespace OMA.R_OeisA7918_conjecture2_R1_H1_R2

theorem log_width {x : ℝ} (big : 4*10^18≤x) : Real.log x^2<Real.sqrt x := by
  let r := Real.sqrt x
  let s := Real.sqrt r
  let t := Real.sqrt s
  have xp : 0≤x := by linarith
  have hr : 0≤r := Real.sqrt_nonneg _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ht : 0≤t := Real.sqrt_nonneg _
  have r2 : r^2=x := Real.sq_sqrt xp
  have s2 : s^2=r := Real.sq_sqrt hr
  have t2 : t^2=s := Real.sq_sqrt hs
  have t8 : 8 < t := by
    by_contra! small
    have smax : s≤64 := by nlinarith [sq_nonneg (t-8),mul_nonneg (by linarith : 0≤8-t) (by linarith : 0≤8+t)]
    have rmax : r≤4096 := by nlinarith [mul_nonneg (by linarith : 0≤64-s) (by linarith : 0≤64+s)]
    nlinarith [mul_nonneg (by linarith : 0≤4096-r) (by linarith : 0≤4096+r)]
  have pow8 : t^8=x := calc
    _ = ((t^2)^2)^2 := by ring
    _ = _ := by rw [t2,s2,r2]
  have logt : Real.log x=8*Real.log t := by rw [← pow8,Real.log_pow];norm_num
  have logt_le := Real.log_le_sub_one_of_pos (by linarith : 0<t)
  have less : Real.log x < s := by nlinarith [mul_pos (by linarith : 0<t-8) (by linarith : 0<t)]
  have lognon : 0≤Real.log x := Real.log_nonneg (by linarith)
  change Real.log x^2<r
  nlinarith [mul_pos (by linarith : 0<s-Real.log x) (by linarith : 0<s+Real.log x)]

theorem end_lt_double {p : ℕ} (big : 4*10^18≤p) : (p:ℝ)+Real.log p^2<2*p := by
  have xp : (4:ℝ)*10^18≤p := by exact_mod_cast big
  have w := log_width xp
  have sn := Real.sqrt_nonneg (p:ℝ)
  have eq := Real.sq_sqrt (Nat.cast_nonneg p : (0:ℝ)≤p)
  have q : Real.sqrt (p:ℝ)≤p := by
    by_contra! h
    nlinarith [mul_pos (show 0 < Real.sqrt (p:ℝ)-p by linarith) (show 0<Real.sqrt (p:ℝ)+p by linarith),sq_nonneg ((p:ℝ)-1)]
  linarith

theorem power_spacing {a b k p : ℕ} (k2 : 2≤k) (ab : a<b) (lo : p<a^k) :
    (p : ℝ)+Real.sqrt p<(b^k:ℕ) := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  have ap : 0<a := by
    by_contra! z
    have az : a=0 := by omega
    rw [az,zero_pow (Nat.succ_ne_zero h)] at lo;omega
  have sq : a^(h+1)≤(a^h)^2 := by rw [← pow_mul];exact Nat.pow_le_pow_right ap (by omega)
  have lt : Real.sqrt (p:ℝ)<(a^h:ℕ) := by
    have pp : (p:ℝ)<((a^h:ℕ):ℝ)^2 := by exact_mod_cast lt_of_lt_of_le lo sq
    have nn := Real.sqrt_nonneg (p:ℝ)
    have eq := Real.sq_sqrt (Nat.cast_nonneg p : (0:ℝ)≤p)
    by_contra! e
    nlinarith [mul_nonneg (show 0≤Real.sqrt (p:ℝ)-(a^h:ℕ) by linarith)
      (show 0≤Real.sqrt (p:ℝ)+(a^h:ℕ) by positivity)]
  have grow : a^(h+1)+a^h ≤ b^(h+1) := calc
    _ = a^h*(a+1) := by ring
    _ ≤ b^h*b := Nat.mul_le_mul (Nat.pow_le_pow_left ab.le _) ab
    _ = _ := (pow_succ _ _).symm
  have grow' : ((a^(h+1):ℕ):ℝ)+(a^h:ℕ)≤(b^(h+1):ℕ) := by exact_mod_cast grow
  have lo' : (p:ℝ)<(a^(h+1):ℕ) := by exact_mod_cast lo
  linarith

theorem one_power {p k a b : ℕ} (big : 4*10^18≤p) (k2 : 2≤k)
    (al : p<a^k) (ar : ((a^k:ℕ):ℝ)<p+Real.log p^2)
    (bl : p<b^k) (br : ((b^k:ℕ):ℝ)<p+Real.log p^2) : a=b := by
  have w := log_width (show (4:ℝ)*10^18≤p by exact_mod_cast big)
  rcases lt_trichotomy a b with lt|eqn|gt
  · linarith [power_spacing k2 lt al]
  · exact eqn
  · linarith [power_spacing k2 gt bl]

open Nat Finset ArithmeticFunction

noncomputable def window (p : ℕ) : Finset ℕ :=
  (Ioo p (2*p)).filter (fun n : ℕ => (n:ℝ)<p+Real.log p^2)

noncomputable def active (p : ℕ) : Finset ℕ :=
  (Icc 2 (2*p).log2).filter (fun k => k.Prime ∧ ∃ a∈Icc 2 (2*p), IsPrimePow a ∧ a^k∈window p)

theorem in_window {p n : ℕ} (big : 4*10^18≤p) :
    n∈window p ↔ p<n ∧ (n:ℝ)<p+Real.log p^2 := by
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    exact ⟨(mem_Ioo.mp h1).1,h2⟩
  · rintro ⟨h1,h2⟩
    have ub := h2.trans (end_lt_double big)
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨h1,by exact_mod_cast ub⟩,h2⟩

theorem weight_bound {p a k : ℕ} (big : 4*10^18≤p) (ap : 2≤a) (kp : 0<k)
    (hit : a^k∈window p) : vonMangoldt (a^k) ≤ Real.log ((p:ℝ)+Real.log p^2)/(k:ℝ) := by
  rw [vonMangoldt_apply_pow kp.ne']
  apply (le_div_iff₀ (show (0:ℝ)<k by exact_mod_cast kp)).mpr
  have ub := (in_window big).mp hit |>.2
  have ln := Real.log_le_log (show (0:ℝ)<(a:ℝ)^k by positivity)
    (show (a:ℝ)^k≤p+Real.log p^2 by exact_mod_cast ub.le)
  rw [Real.log_pow] at ln
  have z := mul_le_mul_of_nonneg_right (vonMangoldt_le_log (n := a)) (Nat.cast_nonneg k : (0:ℝ)≤k)
  linarith only [ln,z]

theorem allocate {p n : ℕ} (big : 4*10^18≤p) (hin : n∈window p)
    (no : ¬n.Prime) (pp : IsPrimePow n) :
    ∃ k∈active p, (∃ a : ℕ, a^k=n) ∧ vonMangoldt n≤Real.log ((p:ℝ)+Real.log p^2)/(k:ℝ) := by
  obtain ⟨r,e,rp,ep,eqn⟩ := (isPrimePow_nat_iff _).mp pp
  have en : e≠1 := by rintro rfl;simp at eqn;exact no (eqn ▸ rp)
  obtain ⟨k,kp,⟨f,ef⟩⟩ := Nat.exists_prime_and_dvd en
  have fp : 0<f := by
    by_contra! h
    have f0 : f=0 := by omega
    simp [f0] at ef;omega
  let a := r^f
  have a2 : 2≤a := rp.two_le.trans (Nat.le_self_pow fp.ne' _)
  have power : a^k=n := by dsimp [a];rw [← pow_mul,mul_comm f k,← ef,eqn]
  have ub := (mem_Ioo.mp (mem_filter.mp hin).1).2
  have ab : a≤2*p := (Nat.le_self_pow kp.ne_zero a).trans (by rw [power];omega)
  have kcap : k≤(2*p).log2 := (Nat.le_log2 (by omega)).mpr (calc
    2^k ≤ a^k := Nat.pow_le_pow_left a2 _
    _ ≤ 2*p := by rw [power];omega)
  refine ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨kp.two_le,kcap⟩,kp,a,mem_Icc.mpr ⟨a2,ab⟩,(isPrimePow_nat_iff _).mpr ⟨r,f,rp,fp,rfl⟩,?_⟩,⟨a,power⟩,?_⟩
  · rwa [power]
  · rw [← power]
    exact weight_bound big a2 kp.pos (power ▸ hin)

theorem assign_sum {S J : Finset ℕ} {f g : ℕ→ℝ} {R : ℕ→ℕ→Prop}
    (assign : ∀ n∈S, ∃ k∈J, R n k ∧ f n≤g k)
    (uniq : ∀ n∈S, ∀ v∈S, ∀ k∈J, R n k → R v k → n=v)
    (nonneg : ∀ k∈J,0≤g k) : ∑ n∈S,f n ≤ ∑ k∈J,g k := by
  classical
  let pick (n : ℕ) := if h : n∈S then (assign n h).choose else 0
  have prop (n : ℕ) (hn : n∈S) : pick n∈J ∧ R n (pick n) ∧ f n≤g (pick n) := by
    simpa only [pick,dif_pos hn] using (assign n hn).choose_spec
  have inj : Set.InjOn pick S := by
    intro n hn v hv eqn
    have nprop := prop n hn
    have vprop := prop v hv
    exact uniq n hn v hv (pick v) vprop.1 (eqn ▸ nprop.2.1) vprop.2.1
  have sub : S.image pick ⊆ J := by
    rintro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    exact (prop n hn).1
  calc
    _ ≤ ∑ n∈S,g (pick n) := sum_le_sum fun n hn => (prop n hn).2.2
    _ = ∑ k∈S.image pick,g k := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun k hk _ => nonneg k hk

theorem nonprime_mass : H2 := by
  intro p big
  let A := (window p).filter (fun n => ¬n.Prime)
  let S := A.filter IsPrimePow
  change (∑ n∈A,vonMangoldt n) ≤ ∑ k∈active p, Real.log ((p:ℝ)+Real.log p^2)/(k:ℝ)
  have eqn : (∑ n∈S,vonMangoldt n)=∑ n∈A,vonMangoldt n := by
    apply sum_subset (filter_subset ..)
    intro n hn omitted
    have no : ¬IsPrimePow n := fun h => omitted (mem_filter.mpr ⟨hn,h⟩)
    rw [vonMangoldt_apply,if_neg no]
  rw [← eqn]
  apply assign_sum (R := fun n k => ∃ a : ℕ, a^k=n)
  · intro n hn
    obtain ⟨ha,pp⟩ := mem_filter.mp hn
    obtain ⟨hin,no⟩ := mem_filter.mp ha
    exact allocate big hin no pp
  · rintro n hn v hv k hk ⟨a,eqA⟩ ⟨b,eqB⟩
    have nI := (in_window big).mp (mem_filter.mp (mem_filter.mp hn).1).1
    have vI := (in_window big).mp (mem_filter.mp (mem_filter.mp hv).1).1
    have k2 := (mem_Icc.mp (mem_filter.mp hk).1).1
    rw [← eqA] at nI
    rw [← eqB] at vI
    have eqn := one_power big k2 nI.1 nI.2 vI.1 vI.2
    rw [← eqA,← eqB,eqn]
  · intro k _
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    have h : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
    linarith [sq_nonneg (Real.log p)]

open Nat Finset ArithmeticFunction

noncomputable def correction (p : ℕ) : ℝ :=
  ∑ n ∈ (window p).filter (fun n => ¬n.Prime ∧ IsPrimePow n),Real.log n.minFac

theorem exact_correction (p : ℕ) :
    correction p = ∑ n∈(window p).filter (fun n => ¬n.Prime),vonMangoldt n := by
  classical
  unfold correction
  simp only [sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases pr : n.Prime <;> by_cases pp : IsPrimePow n <;> simp [vonMangoldt_apply,pr,pp]

theorem exact_gap {p : ℕ} (big : 4*10^18≤p) :
    (∃ q : ℕ,q.Prime ∧ p<q ∧ (q:ℝ)<p+Real.log p^2) ↔
    correction p < ∑ n∈window p,vonMangoldt n := by
  rw [exact_correction,← sum_filter_add_sum_filter_not (window p) Nat.Prime vonMangoldt]
  constructor
  · rintro ⟨q,hp,lo,hi⟩
    have incl : q∈(window p).filter Nat.Prime := mem_filter.mpr ⟨(in_window big).mpr ⟨lo,hi⟩,hp⟩
    have pos := vonMangoldt_pos_iff.mpr hp.prime.isPrimePow
    have le := single_le_sum (f := fun n => vonMangoldt n) (fun _ _ => vonMangoldt_nonneg) incl
    linarith
  · intro lt
    by_contra! none
    have empty : (window p).filter Nat.Prime=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro q hq
      obtain ⟨iq,hp⟩ := mem_filter.mp hq
      obtain ⟨lo,hi⟩ := (in_window big).mp iq
      exact (not_le_of_gt hi) (none q hp lo)
    rw [empty,sum_empty,zero_add] at lt;exact (lt_irrefl _ lt)

theorem prime_reciprocal_bound {p : ℕ} (big : 4*10^18≤p) :
    (∑ k∈active p,Real.log ((p:ℝ)+Real.log p^2)/(k:ℝ)) ≤
      Real.log (2*(p:ℝ))*(∑ k∈(Icc 2 (2*p).log2).filter Nat.Prime,(k:ℝ)⁻¹) := by
  have xp : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
  have endpos : 0<(p:ℝ)+Real.log p^2 := by linarith [sq_nonneg (Real.log p)]
  have lle := Real.log_le_log endpos (end_lt_double big).le
  have ln : 0≤Real.log (2*(p:ℝ)) := Real.log_nonneg (by linarith)
  have sub : active p ⊆ (Icc 2 (2*p).log2).filter Nat.Prime := by
    intro k hk
    obtain ⟨range,prime,_⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨range,prime⟩
  calc
    _ ≤ ∑ k∈active p,Real.log (2*(p:ℝ))*(k:ℝ)⁻¹ := by
      apply sum_le_sum;intro k _;rw [div_eq_mul_inv];gcongr
    _ ≤ ∑ k∈(Icc 2 (2*p).log2).filter Nat.Prime, Real.log (2*(p:ℝ))*(k:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => mul_nonneg ln (by positivity))
    _ = _ := (mul_sum ..).symm

theorem log_harmonic {L : ℕ} (h : 1≤L) :
    (∑ k∈(Icc 2 L).filter Nat.Prime,(k:ℝ)⁻¹) ≤ Real.log L := by
  have raw := harmonic_le_one_add_log L
  simp_rw [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at raw
  rw [← sum_erase_add (Icc 1 L) _ (left_mem_Icc.mpr h)] at raw
  simp only [Nat.cast_one,inv_one] at raw
  have sub : (Icc 2 L).filter Nat.Prime ⊆ (Icc 1 L).erase 1 := by
    intro k hk
    have hkk := mem_Icc.mp (mem_filter.mp hk).1
    exact mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,hkk.2⟩⟩
  have low := sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (k:ℝ)⁻¹) sub (fun k _ _ => by positivity)
  linarith

theorem logarithmic_suffices (lower : ∀ p : ℕ,p.Prime → 4*10^18≤p →
    Real.log (2*(p:ℝ))*Real.log ((2*p).log2) < ∑ n∈window p,vonMangoldt n) : H1 := by
  intro p hp big
  have lower' := lower p hp big
  have cutoff : 1≤(2*p).log2 := (Nat.le_log2 (by omega)).mpr (by norm_num;omega)
  have ln : 0≤Real.log (2*(p:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1≤2*p by omega))
  exact (prime_reciprocal_bound big).trans_lt
    ((mul_le_mul_of_nonneg_left (log_harmonic cutoff) ln).trans_lt lower')

open Nat Finset ArithmeticFunction

theorem sparse_support {p : ℕ} (big : 4*10^18≤p) :
    ((window p).filter (fun n => ¬n.Prime ∧ IsPrimePow n)).card ≤ (active p).card := by
  let S := (window p).filter (fun n => ¬n.Prime ∧ IsPrimePow n)
  have e : (∑ _n∈S,(1:ℝ)) ≤ ∑ _k∈active p,(1:ℝ) := by
    apply assign_sum (R := fun n k => ∃ a : ℕ, a^k=n)
    · intro n hn
      obtain ⟨hit,no,pp⟩ := mem_filter.mp hn
      obtain ⟨k,hk,repr,_⟩ := allocate big hit no pp
      exact ⟨k,hk,repr,le_rfl⟩
    · rintro n hn v hv k hk ⟨a,rfl⟩ ⟨b,rfl⟩
      have aI := (in_window big).mp (mem_filter.mp hn).1
      have bI := (in_window big).mp (mem_filter.mp hv).1
      have k2 := (mem_Icc.mp (mem_filter.mp hk).1).1
      rw [one_power big k2 aI.1 aI.2 bI.1 bI.2]
    · intro k hk;norm_num
  simpa [S] using e

theorem gap_iff_positive_of_empty {p : ℕ} (big : 4*10^18≤p) (none : active p=∅) :
    (∃ q : ℕ,q.Prime ∧ p<q ∧ (q:ℝ)<p+Real.log p^2) ↔ 0<∑ n∈window p,vonMangoldt n := by
  have bound := sparse_support big
  rw [none,card_empty,Nat.le_zero] at bound
  have zero : correction p=0 := by simp [correction,card_eq_zero.mp bound]
  rw [exact_gap big,zero]

end OMA.R_OeisA7918_conjecture2_R1_H1_R2

theorem OMA.solution : OMA.R_OeisA7918_conjecture2_R1_H1_R2.H2 := OMA.R_OeisA7918_conjecture2_R1_H1_R2.nonprime_mass
