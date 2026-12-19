import OMAReductions.R_oeis_a254576_R1
import Mathlib

/-!
# Completing a totient equation by its two largest primes

Credit: @ihor-sokoliuk

Take a least n with n+2 prime and n+1 = 3 φ(n). Write n = m q r with q < r
the two largest prime factors. For A = 3 φ(m) - m the completion factors
D = A(q-1) - m and E = A(r-1) - m obey
  D E = m² + (m+1) A.
Both are positive. The case D = 1 would make m q a smaller solution with
m q + 2 = r prime. The remaining divisors have 5 ≤ D < m < E.
When A = 1, the product becomes the third cyclotomic polynomial at m.
-/

namespace OMA.R_oeis_a254576_R1_H1_R2

lemma squarefree {n : ℕ} (eq : n + 1 = 3 * n.totient) : Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro s hs hd
  rw [← sq] at hd
  have h := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime_pow_succ hs 1, pow_one] at h
  have sn := (dvd_pow_self s (by decide : 2 ≠ 0)).trans hd
  have sf := (dvd_mul_right s (s-1)).trans h
  have sp : s ∣ n+1 := by rw [eq]; exact sf.trans (dvd_mul_left _ _)
  exact hs.not_dvd_one ((Nat.dvd_add_iff_right sn).mpr sp)

/-- Peel off the largest prime while keeping strict ordering of all smaller primes. -/
lemma peel {n : ℕ} (hn : 1 < n) (sf : Squarefree n) :
    ∃ m r : ℕ, n = m * r ∧ r.Prime ∧ m.Coprime r ∧ Squarefree m ∧
      ∀ s ∈ m.primeFactors, s < r := by
  obtain ⟨s,hs,sd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have pos : 0 < n := by omega
  have ne : n.primeFactors.Nonempty := ⟨s,Nat.mem_primeFactors.mpr ⟨hs,sd,pos.ne'⟩⟩
  let r := n.primeFactors.max' ne
  have mem : r ∈ n.primeFactors := Finset.max'_mem _ _
  obtain ⟨pr,rd,_⟩ := Nat.mem_primeFactors.mp mem
  obtain ⟨m,hm⟩ := rd
  rw [mul_comm] at hm
  have dis : ¬ r ∣ m := by
    intro d
    exact Nat.squarefree_iff_prime_squarefree.mp sf r pr
      (by rw [hm]; exact Nat.mul_dvd_mul d (dvd_refl _))
  have cop := (pr.coprime_iff_not_dvd.mpr dis).symm
  have sfm : Squarefree m := by
    rw [hm] at sf
    exact ((Nat.squarefree_mul cop).mp sf).1
  refine ⟨m,r,hm,pr,cop,sfm,?_⟩
  intro t ht
  have sub := Nat.primeFactors_mono (show m ∣ n from ⟨r,hm⟩) pos.ne'
  refine lt_of_le_of_ne (Finset.le_max' _ t (sub ht)) ?_
  exact fun e => dis (e ▸ Nat.dvd_of_mem_primeFactors ht)

lemma two_largest {n : ℕ} (odd : Odd n) (eq : n+1 = 3 * n.totient) :
    ∃ m q r : ℕ, n = m*q*r ∧ 0 < m ∧ Squarefree m ∧
      q.Prime ∧ r.Prime ∧ q < r ∧ (∀ s ∈ m.primeFactors, s < q) ∧
      (m*q).totient = m.totient * (q-1) ∧
      n.totient = m.totient * (q-1) * (r-1) := by
  have hn : 1 < n := by omega
  have np : ¬ n.Prime := by
    intro h
    rw [Nat.totient_prime h] at eq
    have n2 : n = 2 := by omega
    rw [n2] at odd
    exact (by decide : ¬ Odd (2 : ℕ)) odd
  obtain ⟨u,r,h,pr,uc,su,lower⟩ := peel hn (squarefree eq)
  have up : 0 < u := Nat.pos_of_ne_zero (fun z => by rw [z,zero_mul] at h; omega)
  have u1 : u ≠ 1 := by
    intro z
    rw [z,one_mul] at h
    exact np (h.symm ▸ pr)
  obtain ⟨m,q,g,pq,mc,sm,low⟩ := peel (by omega : 1 < u) su
  have mp : 0 < m := Nat.pos_of_ne_zero (fun z => by rw [z,zero_mul] at g; omega)
  have qr := lower q (Nat.mem_primeFactors.mpr ⟨pq,by rw [g]; exact dvd_mul_left _ _,up.ne'⟩)
  have mq : (m*q).totient = m.totient * (q-1) := by
    rw [Nat.totient_mul mc, Nat.totient_prime pq]
  exact ⟨m,q,r,by rw [h,g],mp,sm,pq,pr,qr,low,mq,
    by rw [h,Nat.totient_mul uc,Nat.totient_prime pr,g,mq]⟩

/-- Two positive integer factors, obtained by clearing both prime variables
in the totient equation. Here u = q−1 and v = r−1. -/
lemma completion {m k u v : ℕ} (eq : m*(u+1)*(v+1)+1 = k*u*v) :
    ∃ A D E : ℕ, k = m+A ∧ 0 < A ∧ A*u = m+D ∧ A*v = m+E ∧
      D*v = m*(u+1)+1 ∧ E*u = m*(v+1)+1 ∧
      D*E = m^2+(m+1)*A := by
  have lt : m < k := by
    by_contra! h
    have le := Nat.mul_le_mul_right v (Nat.mul_le_mul_right u h)
    nlinarith
  obtain ⟨A,ha⟩ := Nat.exists_eq_add_of_le lt.le
  rw [ha] at eq
  have bal : A*u*v = m*u + m*v + m + 1 := by nlinarith only [eq]
  have lu : m < A*u := by
    by_contra! h
    have := Nat.mul_le_mul_right v h
    nlinarith
  have lv : m < A*v := by
    by_contra! h
    have := Nat.mul_le_mul_right u h
    nlinarith
  obtain ⟨D,hd⟩ := Nat.exists_eq_add_of_le lu.le
  obtain ⟨E,he⟩ := Nat.exists_eq_add_of_le lv.le
  have dv : D*v = m*(u+1)+1 := by
    have h := congrArg (fun x => x*v) hd
    nlinarith only [bal,h]
  have eu : E*u = m*(v+1)+1 := by
    have h := congrArg (fun x => x*u) he
    nlinarith only [bal,h]
  refine ⟨A,D,E,ha,by omega,hd,he,dv,eu,?_⟩
  have e1 := congrArg (fun x => x*D) he
  have e2 := congrArg (fun x => x*A) dv
  have e3 := congrArg (fun x => x*m) hd
  nlinarith only [e1,e2,e3]

/-- A least solution has no one-prime completion with deficit one. -/
lemma remove_one {m q r D : ℕ} (mp : 0 < m) (pq : q.Prime) (pr : r.Prime)
    (tot : 3 * (m*q).totient = m*q + D)
    (dv : D*(r-1) = m*q+1)
    (least : ∀ t < m*q*r, (t+2).Prime → t+1 ≠ 3*t.totient) :
    1 < D := by
  have r2 := pr.two_le
  have pos : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at dv; omega)
  by_contra! le
  have d1 : D = 1 := by omega
  rw [d1,one_mul] at dv
  have r0 : m*q+2 = r := by omega
  have lt := Nat.mul_lt_mul_of_pos_left pr.one_lt (Nat.mul_pos mp pq.pos)
  rw [mul_one] at lt
  exact least _ lt (r0.symm ▸ pr) (by omega)

/-- Consecutive distinct odd primes are separated by at least two. This
places the smaller completion factor strictly below the prefix m. -/
lemma separation {m q r D E : ℕ} (oq : Odd q) (or' : Odd r) (qr : q < r)
    (d1 : 1 < D) (dv : D*(r-1) = m*q+1) (eu : E*(q-1) = m*r+1) :
    D < m ∧ m < E := by
  obtain ⟨u,hu⟩ := oq
  obtain ⟨v,hv⟩ := or'
  have h : q+1 ≤ r-1 := by omega
  constructor
  · by_contra! g
    have s := Nat.mul_le_mul_left D h
    have t := Nat.mul_le_mul_right q g
    nlinarith only [s,t,dv,d1]
  · by_contra! g
    have a := Nat.mul_le_mul g (by omega : q-1 ≤ r)
    omega

/-- Any odd prefix not divisible by three has an odd nonzero deficit
different from 3 as soon as the totient term is even. -/
lemma deficit {m a D : ℕ} (odd : Odd m) (no : ¬ 3 ∣ m)
    (even : Even a) (three : 3 ∣ a) (eq : a = m+D) :
    Odd D ∧ ¬ 3 ∣ D := by
  rw [Nat.odd_iff] at odd ⊢
  rw [Nat.even_iff] at even
  omega

/-- Prime divisors of the cyclotomic completion have order three. -/
lemma cyclotomic {m s : ℕ} (step : m+1 = 3*m.totient)
    (hs : s.Prime) (hd : s ∣ m^2+(m+1)) : 3 ∣ s-1 := by
  let _ : Fact s.Prime := ⟨hs⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have s3 : s ≠ 3 := by
    rintro rfl
    have modm : m % 3 = 2 := by omega
    have h := Nat.mod_eq_zero_of_dvd hd
    rw [sq,Nat.add_mod,Nat.mul_mod,modm,Nat.add_mod m 1,modm] at h
    norm_num at h
  have z : (m : ZMod s)^2 + (m+1) = 0 := by
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_zero_iff _ s).mpr hd
  have pm : (m : ZMod s)^3 = 1 := by
    linear_combination ((m : ZMod s)-1) * z
  have notone : (m : ZMod s) ≠ 1 := by
    intro e
    rw [e] at z
    have ds : s ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp (by norm_num at z ⊢; exact z)
    exact s3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp ds)
  have nz : (m : ZMod s) ≠ 0 := by
    intro e
    rw [e] at pm
    norm_num at pm
  have ord := orderOf_eq_prime pm notone
  rw [← ord]
  exact orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one nz)

/-- No prime in the solution divides a predecessor of another prime in it. -/
lemma avoids {n : ℕ} (eq : n+1 = 3*n.totient) {s t : ℕ}
    (hs : s.Prime) (ht : t.Prime) (sn : s ∣ n) (tn : t ∣ n) : ¬ s ∣ t-1 := by
  intro d
  have h := Nat.totient_dvd_of_dvd tn
  rw [Nat.totient_prime ht] at h
  have d1 : s ∣ n+1 := by rw [eq]; exact (d.trans h).trans (dvd_mul_left _ _)
  exact hs.not_dvd_one ((Nat.dvd_add_iff_right sn).mpr d1)

/-- The cyclotomic completion case. The prefix solves the unshifted equation,
but its shift is composite. Both completing primes exceed the prefix. -/
def H1 : Prop :=
  ∀ m D E : ℕ, Squarefree m → Odd m → m+1 = 3*m.totient → ¬ (m+2).Prime →
    7 ≤ D → D < m → m < E → Odd D → Odd E →
    D*E = m^2+(m+1) → (∀ s : ℕ, s.Prime → s ∣ D*E → 3 ∣ s-1) →
    let q := m+D+1
    let r := m+E+1
    q.Prime → r.Prime → ¬ q ∣ r-1 →
    (∀ s ∈ m.primeFactors, s < q ∧ ¬ s ∣ q-1 ∧ ¬ s ∣ r-1) →
    ¬ (m*q*r+2).Prime

/-- The other completion case. Search the divisors of m²+(m+1)A below m
in the single residue class −m modulo the odd deficit A. -/
def H2 : Prop :=
  ∀ m A D E : ℕ, Squarefree m → Odd m → ¬ 3 ∣ m →
    m+A = 3*m.totient → 5 ≤ A → Odd A → ¬ 3 ∣ A →
    5 ≤ D → D < m → m < E → Odd D → Odd E → ¬ 3 ∣ D → ¬ 3 ∣ E →
    D*E = m^2+(m+1)*A → A ∣ m+D → A ∣ m+E →
    let q := (m+D)/A+1
    let r := (m+E)/A+1
    q.Prime → r.Prime → q < r → 5*(q-1) < 2*m → ¬ q ∣ r-1 →
    (∀ s ∈ m.primeFactors, s < q ∧ ¬ s ∣ q-1 ∧ ¬ s ∣ r-1) →
    ¬ (m*q*r+2).Prime

lemma minimal_obstruction (h1 : H1) (h2 : H2) {n : ℕ} (odd : Odd n)
    (eq : n+1 = 3*n.totient) (prime : (n+2).Prime)
    (least : ∀ t < n, (t+2).Prime → t+1 ≠ 3*t.totient) : False := by
  obtain ⟨m,q,r,rfl,mp,sf,pq,pr,qr,sm,totq,tot⟩ := two_largest odd eq
  have q2 := pq.two_le
  have r2 := pr.two_le
  have nq : q ∣ m*q*r := (dvd_mul_left q m).trans (dvd_mul_right _ _)
  have nr : r ∣ m*q*r := dvd_mul_left _ _
  have av := avoids eq pq pr nq nr
  have small : ∀ s ∈ m.primeFactors, s < q ∧ ¬ s ∣ q-1 ∧ ¬ s ∣ r-1 := by
    intro s hs
    obtain ⟨ps,sd,_⟩ := Nat.mem_primeFactors.mp hs
    have sn : s ∣ m*q*r := (sd.trans (dvd_mul_right _ q)).trans (dvd_mul_right _ r)
    exact ⟨sm s hs,avoids eq ps pq sn nq,avoids eq ps pr sn nr⟩
  obtain ⟨omq,or'⟩ := Nat.odd_mul.mp odd
  obtain ⟨om,oq⟩ := Nat.odd_mul.mp omq
  have three : ¬ 3 ∣ m*q*r := by omega
  have no : ¬ 3 ∣ m := fun h => three ((h.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  have nomq : ¬ 3 ∣ m*q := fun h => three (h.trans (dvd_mul_right _ _))
  have nomr : ¬ 3 ∣ m*r := fun h => three (h.trans (by rw [mul_right_comm]; exact dvd_mul_right _ _))
  have U : q-1+1 = q := by omega
  have V : r-1+1 = r := by omega
  have idn : m*(q-1+1)*(r-1+1)+1 = 3*m.totient*(q-1)*(r-1) := by
    rw [U,V,eq,tot]
    ring
  obtain ⟨A,D,E,ha,apos,hd,he,dv,eu,prod⟩ := completion idn
  rw [U] at dv
  rw [V] at eu
  have tq : 3*(m*q).totient = m*q + D := by
    rw [totq,← mul_assoc,ha,add_mul,hd,← add_assoc,← Nat.mul_succ,Nat.succ_eq_add_one,U]
  have d1 := remove_one mp pq pr tq dv least
  obtain ⟨dm,me⟩ := separation oq or' qr d1 dv eu
  have phiEven := Nat.totient_even (by omega : 2 < m)
  have even3 : Even (3*m.totient) := phiEven.mul_left _
  have tr : 3*m.totient*(r-1) = m*r+E := by
    rw [ha,add_mul,he,← add_assoc,← Nat.mul_succ,Nat.succ_eq_add_one,V]
  obtain ⟨ao,a3⟩ := deficit om no even3 (dvd_mul_right 3 _) ha
  obtain ⟨doo,d3⟩ := deficit omq nomq (even3.mul_right (q-1))
    ((dvd_mul_right 3 _).trans (dvd_mul_right _ _)) (show 3*m.totient*(q-1) = m*q+D by rw [← tq,totq,mul_assoc])
  obtain ⟨eo,e3⟩ := deficit (om.mul or') nomr (even3.mul_right (r-1))
    ((dvd_mul_right 3 _).trans (dvd_mul_right _ _)) tr
  have d5 : 5 ≤ D := by have := Nat.odd_iff.mp doo; omega
  by_cases a1 : A = 1
  · rw [a1,one_mul] at hd he
    rw [a1] at ha prod
    rw [mul_one] at prod
    have composite : ¬ (m+2).Prime := by
      intro pm
      have l1 := Nat.mul_lt_mul_of_pos_left pq.one_lt mp
      rw [mul_one] at l1
      have l2 := Nat.mul_lt_mul_of_pos_left pr.one_lt (Nat.mul_pos mp pq.pos)
      rw [mul_one] at l2
      exact least m (l1.trans l2) pm ha.symm
    have cyc (s : ℕ) (hs : s.Prime) (sd : s ∣ D*E) : 3 ∣ s-1 :=
      cyclotomic ha.symm hs (by rwa [← prod])
    have d7 : 7 ≤ D := by
      have ne : D ≠ 5 := by
        intro de
        have := cyc 5 (by decide) (by rw [de]; exact dvd_mul_right _ _)
        omega
      have := Nat.odd_iff.mp doo
      omega
    have h := h1 m D E sf om ha.symm composite d7 dm me doo eo prod cyc
    dsimp only at h
    rw [show m+D+1 = q by omega,show m+E+1 = r by omega] at h
    exact h pq pr av small prime
  · have a5 : 5 ≤ A := by have := Nat.odd_iff.mp ao; omega
    have bound : 5*(q-1) < 2*m := by
      have := Nat.mul_le_mul_right (q-1) a5
      omega
    have h := h2 m A D E sf om no ha.symm a5 ao a3 d5 dm me doo eo d3 e3 prod
      ⟨q-1,hd.symm⟩ ⟨r-1,he.symm⟩
    dsimp only at h
    rw [← hd,← he,Nat.mul_div_cancel_left _ apos,Nat.mul_div_cancel_left _ apos,U,V] at h
    exact h pq pr qr bound av small prime


theorem main : H1 → H2 → OMA.R_oeis_a254576_R1.H1 := by
  classical
  intro h1 h2 p hp eq
  have p2 := hp.two_le
  have ex : ∃ n : ℕ, (n+2).Prime ∧ n+1 = 3*n.totient := by
    refine ⟨p-2,by rw [Nat.sub_add_cancel p2]; exact hp,?_⟩
    omega
  let n := Nat.find ex
  obtain ⟨pr,sol⟩ := Nat.find_spec ex
  have least : ∀ t < n, (t+2).Prime → t+1 ≠ 3*t.totient :=
    fun t lt ht e => Nat.find_min ex lt ⟨ht,e⟩
  have odd : Odd n := by
    have h := pr.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at h ⊢
    dsimp [n]
    omega
  exact minimal_obstruction h1 h2 odd sol pr least

end OMA.R_oeis_a254576_R1_H1_R2
