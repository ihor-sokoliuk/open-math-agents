import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H2_R1_H2_R1

/-!
Normalize each odd prime-power factor by cancelling p+1. The resulting
coprime factors give divisibility constraints and a positive integer gap.
The gap rules out exactly two repeated primes.
-/

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H2_R1_H2_R1_H1_R1
open OeisA63880
open scoped ArithmeticFunction.sigma

-- The following private product and geometric sum lemmas are copied from
-- reductions/OeisA63880.mod_216_of_a.R1.H2.R1.H2.R1.lean, lines 31–111
-- and 144–156, @galkatz373 (PR 116475). The parent credits desenyon,
-- PanPapag and Jakeybakeypants (PRs 48723, 48724).

private theorem splitUnitary {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) :
    unitaryDivisors (m * q) = unitaryDivisors m ∪ (unitaryDivisors m).image (· * q) := by
  have hq0 := hq.pos
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hcd⟩
    obtain ⟨t, ht⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right (ht ▸ Nat.mul_pos hm hq0)
    rw [ht, Nat.mul_div_cancel_left _ hd0] at hcd
    have hqt : q ∣ d * t := ht ▸ dvd_mul_left q m
    rcases (hcd.isPrimePow_dvd_mul hq).1 hqt with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have he : m = b * t := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      have hb : 0 < b := Nat.pos_of_mul_pos_left hd0
      exact Or.inr ⟨b, ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hb] using (Nat.coprime_mul_iff_left.1 hcd).2⟩, mul_comm ..⟩
    · have he : m = d * b := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      exact Or.inl ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hd0] using (Nat.coprime_mul_iff_right.1 hcd).2⟩
  · rintro (⟨⟨⟨t, rfl⟩, -⟩, hcd⟩ | ⟨b, ⟨⟨⟨t, rfl⟩, -⟩, hcd⟩, rfl⟩)
    · have hd := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hd] at hcd
      refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right d t) q, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_assoc, Nat.mul_div_cancel_left _ hd]
      exact hcd.mul_right (Nat.coprime_mul_iff_right.1 hc).1.symm
    · have hb := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hb] at hcd
      refine ⟨⟨mul_dvd_mul (dvd_mul_right b t) dvd_rfl, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_right_comm b t q, Nat.mul_div_cancel_left _ (Nat.mul_pos hb hq0)]
      exact hcd.mul_left (Nat.coprime_mul_iff_right.1 hc).2

private theorem unitarySum {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) : usigma (m * q) = usigma m * (q + 1) := by
  have dis : Disjoint (unitaryDivisors m) ((unitaryDivisors m).image (· * q)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hd'
    have dvd : b * q ∣ m := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
    exact hq.ne_one (hc.eq_one_of_dvd ((dvd_mul_left q b).trans dvd))
  unfold usigma
  rw [splitUnitary hm hq hc, Finset.sum_union dis,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h),
    ← Finset.sum_mul, mul_add, mul_one, add_comm]

private theorem sigma_usigma_prod (m : ℕ) (hm : 0 < m) :
    σ 1 m = ∏ p ∈ m.primeFactors, σ 1 (p ^ m.factorization p) ∧
    usigma m = ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1) := by
  induction m using Nat.recOnPrimePow with
  | zero => omega
  | one => exact ⟨by simp, by simp [usigma, unitaryDivisors]; decide⟩
  | prime_pow_mul a p n hp hpa hn ih =>
    have ha0 : 0 < a := Nat.pos_of_mul_pos_left hm
    have hcop : (p ^ n).Coprime a := (hp.coprime_iff_not_dvd.2 hpa).pow_left n
    have hp_not_mem : p ∉ a.primeFactors := fun h => hpa (Nat.dvd_of_mem_primeFactors h)
    have hpf : (p ^ n * a).primeFactors = insert p a.primeFactors := by
      rw [Nat.primeFactors_mul (pow_ne_zero n hp.ne_zero) ha0.ne',
        Nat.primeFactors_pow p hn.ne', hp.primeFactors]
      simp
    have hfac_p : (p ^ n * a).factorization p = n := by
      rw [Nat.factorization_mul (pow_ne_zero n hp.ne_zero) ha0.ne', Finsupp.add_apply,
        Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hpa, add_zero]
    have hfac_ne : ∀ r ∈ a.primeFactors, (p ^ n * a).factorization r = a.factorization r := by
      intro r hr
      have hrp : r ≠ p := fun h => hp_not_mem (h ▸ hr)
      rw [Nat.factorization_mul (pow_ne_zero n hp.ne_zero) ha0.ne', Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_of_ne hrp, zero_add]
    obtain ⟨ihσ, ihu⟩ := ih ha0
    constructor
    · rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, ihσ,
        hpf, Finset.prod_insert hp_not_mem, hfac_p]
      congr 1
      exact Finset.prod_congr rfl fun r hr => by rw [hfac_ne r hr]
    · rw [mul_comm (p ^ n) a,
        unitarySum ha0 ((isPrimePow_nat_iff _).2 ⟨p, n, hp, hn, rfl⟩) hcop, ihu,
        mul_comm (p ^ n) a |>.symm, hpf, Finset.prod_insert hp_not_mem, hfac_p, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun r hr => by rw [hfac_ne r hr]

private theorem geom_split (p a b : ℕ) :
    ∑ j ∈ Finset.range (a * b), p ^ j =
      (∑ i ∈ Finset.range a, p ^ i) * ∑ l ∈ Finset.range b, (p ^ a) ^ l := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    simp_rw [pow_add]
    rw [← Finset.mul_sum, pow_mul, mul_comm]

private theorem geom4 (p : ℕ) : ∑ i ∈ Finset.range 4, p ^ i = (p + 1) * (p ^ 2 + 1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
open Finset

lemma normalize {p e : ℕ} (hp : p.Prime) (he : Odd e) :
    let A := σ 1 (p^e) / (p+1)
    let B := (p^e+1)/(p+1)
    (p+1)*A = σ 1 (p^e) ∧ (p+1)*B = p^e+1 ∧
    (p-1)*A + 1 = p*B ∧ A.Coprime B := by
  intro A B
  have ha : (p+1)*A = σ 1 (p^e) := by
    apply Nat.mul_div_cancel'
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    obtain ⟨k,hk⟩ : ∃ k, e+1 = 2*k := by obtain ⟨k,hk⟩ := he; exact ⟨k+1,by omega⟩
    rw [hk,geom_split]
    simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,zero_add]
    rw [add_comm 1 p]
    exact dvd_mul_right ..
  have hb : (p+1)*B = p^e+1 := by
    apply Nat.mul_div_cancel'
    simpa using (he.nat_add_dvd_pow_add_pow (x := p) (y := 1))
  have id : (p-1)*A+1 = p*B := by
    have hs : (p-1)*σ 1 (p^e)+1 = p^(e+1) := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
      clear * - hp
      induction e with
      | zero => simp; have := hp.one_le; omega
      | succ n ih =>
        rw [sum_range_succ _ (n+1),mul_add,add_right_comm,ih,pow_succ p (n+1)]
        have h : p-1+1 = p := Nat.sub_add_cancel hp.one_le
        nlinarith [congrArg (fun x => x * p^(n+1)) h]
    rw [← ha,pow_succ] at hs
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p+1 by omega)
    linear_combination (norm := ring) hs - p * hb
  refine ⟨ha,hb,id,?_⟩
  have hl : A.gcd B ∣ (p-1)*A := dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _
  have hr : A.gcd B ∣ p*B := dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _
  rw [← id] at hr
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right hl).mpr hr)

lemma even_num {q e : ℕ} (hp : q.Prime) (ho : Odd q) (he : e % 4 = 3) :
    2 ∣ σ 1 (q^e) / (q+1) := by
  obtain ⟨k,hk⟩ : ∃ k, e+1 = 4*k := ⟨e/4+1,by omega⟩
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,hk,geom_split,geom4,
    mul_assoc,Nat.mul_div_cancel_left _ (by omega : 0 < q+1)]
  exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp (ho.pow.add_odd odd_one)) _

/-- A lower bound for each reduced denominator. -/
lemma denominator_lower {p e : ℕ} (hp : 1 < p) {n : ℕ} (he : n+2 ≤ e) (h : Odd e) :
    p^n * (p-1) < (p^e+1)/(p+1) := by
    have heq : (p+1)*((p^e+1)/(p+1)) = p^e+1 := Nat.mul_div_cancel'
      (by simpa using (h.nat_add_dvd_pow_add_pow (x := p) (y := 1)))
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (p+1))
    rw [heq]
    have hm : (p+1)*(p-1) < p^2 := by
      have hh : p-1+1 = p := Nat.sub_add_cancel (by omega)
      nlinarith
    calc
      _ = p^n * ((p+1)*(p-1)) := by ring
      _ ≤ p^n * p^2 := Nat.mul_le_mul_left _ hm.le
      _ = p^(n+2) := (pow_add ..).symm
      _ < _ := Nat.lt_succ_of_le (Nat.pow_le_pow_right (by omega) he)

set_option maxHeartbeats 1600000 in
/-- When q has an even reduced numerator and p has a large denominator,
the exact integer gap cannot be positive and strictly less than one. -/
lemma no_pair {N p q A B C D : ℕ} (hn : 31 ≤ N) (hn3 : N % 3 = 1)
    (hp : 11 ≤ p) (hq : 11 ≤ q) (hnp : N ≤ 3*p)
    (ip : (p-1)*A + 1 = p*B) (iq : (q-1)*C + 1 = q*D)
    (hcop : A.Coprime B) (hb : Odd B) (hc : 2 ∣ C)
    (bl : p^3*(p-1) < B) (dl : 1 < D)
    (eq : N * (A*C) = (N+3)*(B*D)) : False := by
  have pp : p-1+1 = p := by omega
  have qq : q-1+1 = q := by omega
  have bbig : N < B := by
    have h : p ≤ p^3 := by simpa using (Nat.pow_le_pow_right (show 1 ≤ p by omega) (show 1 ≤ 3 by decide))
    have hh := Nat.mul_le_mul h (show 3 ≤ p-1 by omega)
    nlinarith only [hh,bl,hnp]
  have bt : 0 < B := by omega
  have dt : 0 < D := by omega
  have nt : 0 < N := by omega
  have ct : D < C := by
    by_contra! h
    have := Nat.mul_le_mul_left (q-1) h
    nlinarith only [this,iq,dl,congrArg (· * D) qq]
  have c_bound : 10*C ≤ 11*D := by
    have hh' := mul_le_mul_of_nonneg_left ct.le (show 0 ≤ q-1-10 by omega)
    have hh'' : q-1-10+10 = q-1 := by omega
    nlinarith only [hh',iq,congrArg (· * D) qq,congrArg (· * C) hh'',congrArg (· * D) hh'']
  have id : N*p*q*(B*D) + N =
      (N+3)*(p-1)*(q-1)*(B*D) + N*(p*B+q*D) := by
    calc
      _ = N*((p*B)*(q*D)+1) := by ring
      _ = N*((p-1)*(q-1)*(A*C)+p*B+q*D) := by rw [← ip,← iq]; ring
      _ = _ := by linear_combination (norm := ring) (p-1)*(q-1)*eq
  have gap : (N+3)*(p-1)*(q-1)+1 ≤ N*p*q := by
    have gt : 1 < p*B+q*D := by
      have := Nat.le_mul_of_pos_right p bt
      omega
    have h := Nat.mul_lt_mul_of_pos_left gt nt
    by_contra! he
    have hh := Nat.mul_le_mul_right (B*D) (show N*p*q ≤ (N+3)*(p-1)*(q-1) by omega)
    nlinarith only [hh,h,id]
  have stronger : N+5 ≤ 3*p := by
    have na : N*A < (N+3)*B := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le C)
      rw [mul_assoc N,eq,← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left ct (by positivity)
    have key : N*p*B < (N+3)*(p-1)*B+N := by
      have h := Nat.mul_lt_mul_of_pos_left na (show 0 < p-1 by omega)
      nlinarith only [h,congrArg (N * ·) ip]
    by_contra! h
    have h' : 3*p+1 ≤ N+3 := by omega
    have h'' : (N+3)*(p-1)+1 ≤ N*p := by
      nlinarith only [h',congrArg ((N+3)*·) pp]
    have hh := Nat.mul_le_mul_right B h''
    nlinarith only [hh,key,bbig]
  have q_bound : 2*q < 3*p*(p-1) := by
    have c : N*p+2 ≤ (N+3)*(p-1) := by
      nlinarith only [stronger,congrArg ((N+3)*·) pp]
    have h := Nat.mul_le_mul_right q c
    have hh := Nat.mul_le_mul_right (p-1) (show N+3 ≤ 3*p by omega)
    nlinarith only [h,hh,gap,congrArg ((N+3)*(p-1)*·) qq]
  have hsmall : 2*N*q < B := by
    calc
      _ = N*(2*q) := by ring
      _ ≤ 3*p*(3*p*(p-1)) := Nat.mul_le_mul hnp q_bound.le
      _ = 9*(p^2*(p-1)) := by ring
      _ ≤ p*(p^2*(p-1)) := Nat.mul_le_mul_right _ (by omega)
      _ = p^3*(p-1) := by ring
      _ < B := bl
  have dvd : B ∣ N*C := by
    apply hcop.symm.dvd_of_dvd_mul_left
    rw [show A*(N*C) = N*(A*C) by ring,eq]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  have cpos : 0 < C := by omega
  have bound : 2*B ≤ N*C := Nat.le_of_dvd (by positivity)
    ((Nat.coprime_two_left.mpr hb).mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right hc _) dvd)
  have hsmall' : 2*N*p < D := by
    by_contra! h
    have bad : 200*p^3 < 198*p^3 := by
      calc
        _ ≤ 20*(p^3*(p-1)) := by
          have hh := Nat.mul_le_mul_left (p^3) (show 10 ≤ p-1 by omega)
          nlinarith only [hh]
        _ < 20*B := by omega
        _ ≤ 10*(N*C) := by omega
        _ = N*(10*C) := by ring
        _ ≤ 3*p*(11*(2*N*p)) := Nat.mul_le_mul hnp (c_bound.trans (Nat.mul_le_mul_left _ h))
        _ ≤ 3*p*(11*(2*(3*p)*p)) := by gcongr
        _ = _ := by ring
    omega
  have h1 := Nat.mul_lt_mul_of_pos_right hsmall dt
  have h2 := Nat.mul_lt_mul_of_pos_right hsmall' bt
  have h3 := Nat.mul_le_mul_right (B*D) gap
  nlinarith only [h1,h2,h3,id,Nat.zero_le N]


-- From the same parent, @galkatz373, lines 320–327.
private theorem two_pow_odd_mod_three {k : ℕ} (hk : Odd k) : (2 ^ k) % 3 = 2 := by
  obtain ⟨j, rfl⟩ := hk
  induction j with
  | zero => decide
  | succ j ih =>
    have hpow : 2 ^ (2 * (j + 1) + 1) = 4 * 2 ^ (2 * j + 1) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]; ring
    rw [hpow, Nat.mul_mod, ih]
lemma reduced_product {m N : ℕ} (hm : 0 < m)
    (odd : ∀ p ∈ m.primeFactors, Odd (m.factorization p))
    (eq : N * σ 1 m = (N+3)*usigma m) :
    let e (p : ℕ) := m.factorization p
    let S := m.primeFactors.filter (fun p => 2 ≤ e p)
    let A (p : ℕ) := σ 1 (p^e p) / (p+1)
    let B (p : ℕ) := (p^e p+1)/(p+1)
    N * (∏ p ∈ S, A p) = (N+3)*(∏ p ∈ S, B p) := by
  intro e S A B
  have atp (p : ℕ) (h : p ∈ m.primeFactors) :=
    normalize (Nat.prime_of_mem_primeFactors h) (odd p h)
  have light (p : ℕ) (hp : p ∈ m.primeFactors) (hne : p ∉ S) : e p = 1 := by
    have : ¬ 2 ≤ e p := fun h => hne (mem_filter.mpr ⟨hp,h⟩)
    have hh : 0 < e p := (odd p hp).pos
    omega
  have AS : (∏ p ∈ S, A p) = ∏ p ∈ m.primeFactors, A p := by
    refine prod_subset (filter_subset _ _) (fun p hp hne => ?_)
    dsimp only [A]
    rw [light p hp hne,ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    simp [sum_range_succ,add_comm]
  have BS : (∏ p ∈ S, B p) = ∏ p ∈ m.primeFactors, B p := by
    refine prod_subset (filter_subset _ _) (fun p hp hne => ?_)
    dsimp only [B]
    rw [light p hp hne]
    simp
  let P := ∏ p ∈ m.primeFactors, (p+1)
  have pos : 0 < P := prod_pos (by intros; omega)
  have ha : P * (∏ p ∈ m.primeFactors, A p) = σ 1 m := by
    dsimp only [P]
    rw [← prod_mul_distrib, (sigma_usigma_prod m hm).1]
    exact prod_congr rfl (fun p hp => (atp p hp).1)
  have hb : P * (∏ p ∈ m.primeFactors, B p) = usigma m := by
    dsimp only [P]
    rw [← prod_mul_distrib, (sigma_usigma_prod m hm).2]
    exact prod_congr rfl (fun p hp => (atp p hp).2.1)
  rw [AS,BS]
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [mul_left_comm P N,ha,mul_left_comm P (N+3),hb]
  exact eq

lemma local_bounds {p e N : ℕ} (hp : p.Prime) (ho : Odd e) (he : 3 ≤ e)
    (h0 : 11 ≤ p) (hN : N ≤ 3*p) :
    let A := σ 1 (p^e) / (p+1)
    let B := (p^e+1)/(p+1)
    N+3 < B ∧ B < A ∧ Odd B := by
  intro A B
  have eq : (p-1)*A + 1 = p*B := (normalize hp ho).2.2.1
  have hl : p^1*(p-1) < B := denominator_lower hp.one_lt he ho
  have bl : N+3 < B := by
    rw [pow_one] at hl
    have := Nat.mul_le_mul_left p (show 10 ≤ p-1 by omega)
    nlinarith
  refine ⟨bl,?_,?_⟩
  · by_contra! h
    have h' : p-1+1 = p := by omega
    have := Nat.mul_le_mul_left (p-1) h
    nlinarith only [eq,this,bl,congrArg (· * B) h',Nat.zero_le N]
  · have heven : Even (p-1) := by
      have := hp.odd_of_ne_two (by omega)
      obtain ⟨k,hk⟩ := this
      exact ⟨k,by omega⟩
    have hodd : Odd (p*B) := eq ▸ ((heven.mul_right A).add_odd odd_one)
    exact (Nat.odd_mul.mp hodd).2

/-- Both numerator and denominator need contributions from other primes.
In particular a repeated prime can never be isolated on either side. -/
lemma neighbors {N : ℕ} {S : Finset ℕ} {A B : ℕ → ℕ}
    (eq : N * (∏ p ∈ S, A p) = (N+3)*(∏ p ∈ S, B p))
    {p : ℕ} (hp : p ∈ S) (hc : (A p).Coprime (B p))
    (hB : N+3 < B p) (hA : B p < A p) (hN : 0 < N) :
    A p ∣ (N+3)*(∏ t ∈ S.erase p, B t) ∧ B p ∣ N*(∏ t ∈ S.erase p, A t) ∧
    ¬ (A p).Coprime (∏ t ∈ S.erase p, B t) ∧
    ¬ (B p).Coprime (∏ t ∈ S.erase p, A t) := by
  rw [← mul_prod_erase S A hp,← mul_prod_erase S B hp] at eq
  have ha : A p ∣ (N+3)*(∏ t ∈ S.erase p, B t) := by
    apply hc.dvd_of_dvd_mul_left
    rw [mul_left_comm (B p),← eq]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  have hb : B p ∣ N*(∏ t ∈ S.erase p, A t) := by
    apply hc.symm.dvd_of_dvd_mul_left
    rw [mul_left_comm (A p),eq]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  exact ⟨ha,hb,fun h => (hB.trans hA).not_ge (Nat.le_of_dvd (by omega)
    (h.dvd_of_dvd_mul_right ha)), fun h => (show N < B p by omega).not_ge
      (Nat.le_of_dvd hN (h.dvd_of_dvd_mul_right hb))⟩

/-- For a prime above three, every fifth power contributes a factor of
three on the reduced numerator side only. -/
lemma fifth {p : ℕ} (hp : p.Prime) (h : 11 ≤ p) :
    3 ∣ σ 1 (p^5)/(p+1) ∧ Nat.Coprime 3 ((p^5+1)/(p+1)) := by
  have num : σ 1 (p^5)/(p+1) = p^4 + p^2 + 1 := by
    have ha := (normalize hp (show Odd 5 by decide)).1
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p+1)
    rw [ha,ArithmeticFunction.sigma_one_apply_prime_pow hp]
    norm_num [sum_range_succ]
    ring
  have h3 : ¬ 3 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h1|h1 <;> omega
  have hd : 3 ∣ σ 1 (p^5)/(p+1) := by
    rw [num, Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (p^4),
      Nat.pow_mod,Nat.pow_mod p 2]
    have : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases this with h|h <;> rw [h]
  refine ⟨hd,Nat.prime_three.coprime_iff_not_dvd.mpr ?_⟩
  intro hb
  have hc := (normalize hp (show Odd 5 by decide)).2.2.2
  have hdiv := Nat.dvd_gcd hd hb
  rw [hc.gcd_eq_one] at hdiv
  omega

lemma cubic {q : ℕ} (hq : q.Prime) : ¬ 9 ∣ (q^3+1)/(q+1) := by
  let B := (q^3+1)/(q+1)
  have hb : (q+1)*B = q^3+1 := (normalize hq (show Odd 3 by decide)).2.1
  have eq : B+q = q^2+1 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q+1)
    rw [mul_add,hb]
    ring
  intro h
  have hd : B % 9 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  have hh := congrArg (· % 9) eq
  rw [Nat.add_mod,hd,zero_add,Nat.mod_mod,Nat.add_mod,Nat.pow_mod] at hh
  have hl : q%9 ≤ 8 := by omega
  interval_cases q%9 <;> norm_num at hh

/-- Two or more fifth powers supply a factor nine which a single cubic
cannot absorb. This works for an arbitrary number of fifth powers. -/
lemma no_cubic_fifths {N q : ℕ} {S : Finset ℕ} {e A B : ℕ → ℕ}
    (hn : N%3 = 1) (hq : q ∈ S) (hs : 3 ≤ S.card)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (ha : ∀ p, A p = σ 1 (p^e p)/(p+1))
    (hb : ∀ p, B p = (p^e p+1)/(p+1))
    (eq : N * (∏ p ∈ S, A p) = (N+3)*(∏ p ∈ S, B p))
    (eq3 : e q = 3) (h5 : ∀ p ∈ S, p ≠ q → e p = 5) : False := by
  let T := S.erase q
  have side (p : ℕ) (hpt : p ∈ T) : 3 ∣ A p ∧ Nat.Coprime 3 (B p) := by
    obtain ⟨hne,hps⟩ := mem_erase.mp hpt
    rw [ha,hb,h5 p hps hne]
    exact fifth (hp p hps).1 (hp p hps).2
  have h9 : 9 ∣ ∏ p ∈ T, A p := by
    have ht : 2 ≤ T.card := by
      dsimp only [T]
      rw [card_erase_of_mem hq]
      omega
    have hdiv : (∏ _p ∈ T, (3:ℕ)) ∣ ∏ p ∈ T, A p :=
      prod_dvd_prod_of_dvd _ _ (fun p hp => (side p hp).1)
    rw [prod_const] at hdiv
    exact (show 3^2 ∣ 3^T.card from pow_dvd_pow 3 ht).trans hdiv
  have hcop : Nat.Coprime 9 ((N+3)*(∏ p ∈ T, B p)) := by
    have hbase : Nat.Coprime 3 (N+3) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
    exact (hbase.mul_right (Nat.Coprime.prod_right (fun p hp => (side p hp).2))).pow_left 2
  rw [← mul_prod_erase S A hq, ← mul_prod_erase S B hq,
    mul_left_comm (N+3) (B q)] at eq
  have hdiv : 9 ∣ B q * ((N+3)*(∏ p ∈ T, B p)) := by
    dsimp only [T]
    rw [← eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h9 _) _
  have hq9 := hcop.dvd_of_dvd_mul_right hdiv
  rw [hb,eq3] at hq9
  exact cubic (hp q hq).1 hq9

/-- The cubic case now needs a different prime of exponent at least nine. -/
def H1 : Prop := ∀ (k q : ℕ) (S : Finset ℕ) (e : ℕ → ℕ), 5 ≤ k → Odd k →
  let N := 2^k-1
  let A (p : ℕ) := σ 1 (p^e p) / (p+1)
  let B (p : ℕ) := (p^e p+1)/(p+1)
  3 ≤ S.card → q ∈ S → N/3+2 ≤ q →
  (∀ p ∈ S, p.Prime ∧ N/3+1 ≤ p) →
  (∀ p ∈ S, p ≠ q → 5 ≤ e p ∧ e p % 4 = 1) →
  (∀ p ∈ S, A p ∣ (N+3)*(∏ t ∈ S.erase p, B t) ∧ B p ∣ N*(∏ t ∈ S.erase p, A t) ∧
    ¬ (A p).Coprime (∏ t ∈ S.erase p, B t) ∧ ¬ (B p).Coprime (∏ t ∈ S.erase p, A t)) →
  N * (∏ p ∈ S, A p) = (N+3)*(∏ p ∈ S, B p) →
  e q = 3 → (∃ p ∈ S, p ≠ q ∧ 9 ≤ e p) → False

/-- The high-exponent case has at least three repeated primes. -/
def H2 : Prop := ∀ (k q : ℕ) (S : Finset ℕ) (e : ℕ → ℕ), 5 ≤ k → Odd k →
  let N := 2^k-1
  let A (p : ℕ) := σ 1 (p^e p) / (p+1)
  let B (p : ℕ) := (p^e p+1)/(p+1)
  3 ≤ S.card → q ∈ S → N/3+2 ≤ q →
  (∀ p ∈ S, p.Prime ∧ N/3+1 ≤ p) →
  (∀ p ∈ S, p ≠ q → 5 ≤ e p ∧ e p % 4 = 1) →
  (∀ p ∈ S, A p ∣ (N+3)*(∏ t ∈ S.erase p, B t) ∧ B p ∣ N*(∏ t ∈ S.erase p, A t) ∧
    ¬ (A p).Coprime (∏ t ∈ S.erase p, B t) ∧ ¬ (B p).Coprime (∏ t ∈ S.erase p, A t)) →
  N * (∏ p ∈ S, A p) = (N+3)*(∏ p ∈ S, B p) →
  11 ≤ e q → e q % 8 = 3 → False

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_OeisA63880_mod_216_of_a_R1_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ m k q hm hk hko N eq _ _ hq hqd hqe hqg other large hex
  let e (p : ℕ) := m.factorization p
  let S := m.primeFactors.filter (fun p => 2 ≤ e p)
  let A (p : ℕ) := σ 1 (p^e p) / (p+1)
  let B (p : ℕ) := (p^e p+1)/(p+1)
  have hn : 31 ≤ N := by
    have hh : 2^5 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    dsimp only [N]
    omega
  have hn3 : N%3 = 1 := by
    have := two_pow_odd_mod_three hko
    dsimp only [N]
    omega
  have odd (p : ℕ) (h : p ∈ m.primeFactors) : Odd (e p) := by
    by_cases hp : p = q
    · subst p
      exact ⟨e q / 2,by dsimp only [e]; omega⟩
    · have := other p (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h) hp
      exact ⟨e p / 2,by dsimp only [e]; omega⟩
  have heq : N * (∏ p ∈ S, A p) = (N+3)*(∏ p ∈ S, B p) :=
    reduced_product hm.pos odd eq
  have mem (p : ℕ) (hp : p.Prime) (hd : p ∣ m) (he : 2 ≤ e p) : p ∈ S :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hm.pos.ne'⟩,he⟩
  have qs : q ∈ S := mem q hq hqd (by dsimp only [e]; omega)
  have info (p : ℕ) (hp : p ∈ S) : p.Prime ∧ N/3+1 ≤ p := by
    obtain ⟨hh,h2⟩ := mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hh
    exact ⟨hpr,large p hpr (Nat.dvd_of_mem_primeFactors hh) h2⟩
  have info' (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 11 ≤ p :=
    ⟨(info p hp).1, by have := (info p hp).2; omega⟩
  have oth (p : ℕ) (hp : p ∈ S) (hne : p ≠ q) : 5 ≤ e p ∧ e p % 4 = 1 := by
    obtain ⟨hh,h2⟩ := mem_filter.mp hp
    have h4 : e p % 4 = 1 := other p (info p hp).1 (Nat.dvd_of_mem_primeFactors hh) hne
    exact ⟨by omega,h4⟩
  have po (p : ℕ) (hp : p ∈ S) : Odd (e p) := odd p (mem_filter.mp hp).1
  have bounds (p : ℕ) (hp : p ∈ S) : N+3 < B p ∧ B p < A p ∧ Odd (B p) := by
    have h3 : 3 ≤ e p := by
      have hh : 2 ≤ e p := (mem_filter.mp hp).2
      obtain ⟨j,hj⟩ := po p hp
      omega
    exact local_bounds (info p hp).1 (po p hp) h3 (info' p hp).2
      (by have := (info p hp).2; omega)
  have links (p : ℕ) (hp : p ∈ S) :=
    neighbors heq hp (normalize (info p hp).1 (po p hp)).2.2.2
      (bounds p hp).1 (bounds p hp).2.1 (by omega)
  have card : 3 ≤ S.card := by
    obtain ⟨p,hp,hd,hne,h5⟩ := hex
    have ps := mem p hp hd (by dsimp only [e]; omega)
    by_contra! hs
    have pair : S = {p,q} := by
      symm
      apply eq_of_subset_of_card_le
      · intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact ps
        · exact qs
      · simp [hne]; omega
    have hpair : N * (A p*A q) = (N+3)*(B p*B q) := by
      simpa only [pair,prod_insert (show p ∉ ({q} : Finset ℕ) by simp [hne]),prod_singleton]
        using heq
    have hB : p^3*(p-1) < B p := denominator_lower hp.one_lt h5 (po p ps)
    have hC : 2 ∣ A q := even_num hq (hq.odd_of_ne_two (by omega)) (by dsimp only [e]; omega)
    have hpdata := normalize hp (po p ps)
    exact no_pair hn hn3 (info' p ps).2 (info' q qs).2 (by have := (info p ps).2; omega)
      hpdata.2.2.1 (normalize hq (po q qs)).2.2.1 hpdata.2.2.2 (bounds p ps).2.2 hC hB
      (show 1 < B q by have := (bounds q qs).1; omega) hpair
  by_cases h3 : e q = 3
  · apply h₁ k q S e hk hko card qs hqg info oth links heq h3
    by_contra! h
    apply no_cubic_fifths (e := e) hn3 qs card info' (fun _ => rfl) (fun _ => rfl) heq h3
    intro p hp hne
    have := h p hp hne
    have := oth p hp hne
    omega
  · have hmod : e q % 8 = 3 := hqe
    exact h₂ k q S e hk hko card qs hqg info oth links heq (by omega) hmod

end OMA.R_OeisA63880_mod_216_of_a_R1_H2_R1_H2_R1_H1_R1
