import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R2

/-!
# Forced prime divisors at two Fermat factors

Credit: @ihor-sokoliuk
The first-factor argument builds on the observation in the public problem notes
that a quotient divided by the first Fermat factor is 2 modulo 3.

Let a be the exponent of two, p and q the factors of the seventh Fermat number,
and u, v their valuations in a. At levels j = 1,...,u we find distinct primes
of order 256 p^j dividing 2^a+1. These primes are 2 modulo 3, so their squares
divide n. At the corresponding q levels the residue is unavailable. Instead,
each level consumes either a further large repeated prime or a simple prime
r with 256 q dividing r-1. For the set T of all such simple divisors of 2^a+1
we prove a joint divisibility statement. Both branches also get a small prime
witness whose upper bound decreases with the number of large repeated primes.

The unitary product identity, modulo-three extraction and Erdos1052C22 estimates
are used through the imported reductions. Sources for the estimates and parent
https://github.com/lefttosolve2/open-math-agents/blob/242d8533ea22b83160b08e55f8c59cafee71a67d/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.lean
https://github.com/lefttosolve2/open-math-agents/pull/55134
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

/-- The valuation of a step quotient at any odd prime dividing its denominator. -/
lemma step_val {x p r b : ℕ} (hr : r.Prime) (ro : Odd r) (po : Odd p)
    (hd : r ∣ x + 1) (eqn : x ^ p + 1 = (x + 1) * b) :
    padicValNat r b = padicValNat r p := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hb : b ≠ 0 := by
    rintro rfl
    simp at eqn
  have h := padicValNat.pow_add_pow ro hd
    (fun d => hr.not_dvd_one ((Nat.dvd_add_iff_right d).mpr hd)) po
  rw [one_pow, eqn, padicValNat.mul (by positivity) hb] at h
  exact Nat.add_left_cancel h

/-- Remove the unique copy of p from the quotient and extract a genuinely new
prime. If p is 2 modulo 3, it can be chosen 2 modulo 3 too. -/
lemma fresh {x p : ℕ} (hp : p.Prime) (hbig : 3 ≤ p) (hx : 4 ≤ x)
    (hd : p ∣ x + 1) (hx3 : x % 3 = 1) (xe : Even x) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ x ^ p + 1 ∧ ¬ r ∣ x + 1 ∧ (p % 3 = 2 → r % 3 = 2) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have po := hp.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := po.nat_add_dvd_pow_add_pow x 1
  rw [one_pow] at hb
  have bp : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
  have val := step_val hp po po hd hb
  rw [padicValNat.self hp.one_lt] at val
  have pb : p ∣ b := dvd_of_one_le_padicValNat val.ge
  obtain ⟨c, hc⟩ := pb
  have cb : c ≠ 1 := by
    intro h
    rw [h, mul_one] at hc
    have p_le := Nat.le_of_dvd (Nat.succ_pos _) hd
    have lt : (x + 1) * p < x ^ p + 1 := by
      have sq : (x + 1) * (x + 1) ≤ x ^ 3 := by
        nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg (x : ℕ))]
      exact lt_of_le_of_lt ((Nat.mul_le_mul_left _ p_le).trans
        (sq.trans (Nat.pow_le_pow_right (by omega) hbig))) (Nat.lt_succ_self _)
    rw [hc] at hb; rw [hb] at lt
    omega
  obtain ⟨r, hr, rc, res⟩ : ∃ r : ℕ, r.Prime ∧ r ∣ c ∧ (p % 3 = 2 → r % 3 = 2) := by
    by_cases h : p % 3 = 2
    · have left : x ^ p % 3 = 1 := by rw [Nat.pow_mod, hx3, one_pow]; decide
      have right : (x + 1) % 3 = 2 := by omega
      have hmod : ((x + 1) * (p * c)) % 3 = 2 := by rw [← hc, ← hb]; omega
      rw [Nat.mul_mod, right, Nat.mul_mod p, h] at hmod
      obtain ⟨r, hr, rc, res⟩ := exists_prime_mod3 c (by omega)
      exact ⟨r, hr, rc, fun _ => res⟩
    · obtain ⟨r, hr, rc⟩ := Nat.exists_prime_and_dvd cb
      exact ⟨r, hr, rc, fun t => (h t).elim⟩
  have rb : r ∣ b := by rw [hc]; exact rc.trans (dvd_mul_left _ _)
  have rd : r ∣ x ^ p + 1 := by rw [hb]; exact rb.trans (dvd_mul_left _ _)
  have r2 : r ≠ 2 := by
    intro e
    rw [e] at rd
    have de := (dvd_pow_self x hp.ne_zero)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right ((even_iff_two_dvd.mp xe).trans de)).mpr rd)
  refine ⟨r, hr, r2, rd, ?_, res⟩
  intro old
  have rp : r ≠ p := by
    rintro rfl
    have sq : r ^ 2 ∣ b := by rw [hc, sq]; exact Nat.mul_dvd_mul (dvd_refl _) rc
    have := (padicValNat_dvd_iff_le bp.ne').mp sq
    omega
  let _ : Fact r.Prime := ⟨hr⟩
  have valr := step_val hr (hr.odd_of_ne_two r2) po old hb
  rw [padicValNat.eq_zero_of_not_dvd (mt (Nat.prime_dvd_prime_iff_eq hr hp).mp rp)] at valr
  have hv : 1 ≤ padicValNat r b := (padicValNat_dvd_iff_le bp.ne').mp (by simpa using rb)
  omega


/-- The first appearance of an odd divisor at level j+1 determines the order exactly. -/
lemma level_order {r p j : ℕ} (hr : r.Prime) (r2 : r ≠ 2) (hp : p.Prime)
    (po : Odd p) (hd : r ∣ 2 ^ (128 * p ^ (j+1)) + 1)
    (hold : ¬ r ∣ 2 ^ (128 * p ^ j) + 1) :
    orderOf (2 : ZMod r) = 256 * p ^ (j+1) := by
  let _ : Fact r.Prime := ⟨hr⟩
  have zne : (2 : ZMod r) ≠ 0 := by
    intro h
    have d := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    exact r2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d)
  have hneg : (2 : ZMod r) ^ (128 * p ^ (j+1)) + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ r).mpr hd
  have nd2 : ¬ orderOf (2 : ZMod r) ∣ 128 * p ^ (j+1) := by
    intro h
    rw [orderOf_dvd_iff_pow_eq_one.mp h, one_add_one_eq_two] at hneg
    exact zne hneg
  have ndp : ¬ orderOf (2 : ZMod r) ∣ 256 * p ^ j := by
    intro h
    have hs := orderOf_dvd_iff_pow_eq_one.mp h
    rw [show 256 * p ^ j = (128 * p ^ j) * 2 by ring, pow_mul] at hs
    rw [pow_succ, ← mul_assoc, pow_mul _ (128 * p ^ j) p] at hneg
    obtain ⟨k, hk⟩ := po
    rw [hk] at hs hold
    rw [hk, pow_succ, pow_mul, hs, one_pow, one_mul] at hneg
    apply hold
    exact (ZMod.natCast_eq_zero_iff _ r).mp (by simpa using hneg)
  have o : orderOf (2 : ZMod r) ∣ 256 * p ^ (j+1) := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [show 256 * p ^ (j+1) = (128 * p ^ (j+1)) * 2 by ring, pow_mul]
    rw [eq_neg_of_add_eq_zero_left hneg]
    norm_num
  obtain ⟨k,hk⟩ := o
  suffices k = 1 by rw [hk, this, mul_one]
  by_contra h
  obtain ⟨t, ht, td⟩ := Nat.exists_prime_and_dvd h
  have td' : t ∣ 256 * p ^ (j+1) := hk ▸ td.trans (dvd_mul_left _ _)
  rcases ht.dvd_mul.mp td' with d|d
  · have t2 := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp
      (ht.dvd_of_dvd_pow (show t ∣ 2 ^ 8 from d))
    subst t
    apply nd2
    apply Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 2)
    rw [show 128 * p ^ (j+1) * 2 = 256 * p ^ (j+1) by ring, hk]
    exact Nat.mul_dvd_mul (dvd_refl _) td
  · have tp := (Nat.prime_dvd_prime_iff_eq ht hp).mp (ht.dvd_of_dvd_pow d)
    subst t
    apply ndp
    apply Nat.dvd_of_mul_dvd_mul_right hp.pos
    rw [mul_assoc, ← pow_succ, hk]
    exact Nat.mul_dvd_mul (dvd_refl _) td

/-- Produce as many distinct new prime divisors as the p-adic valuation of a. -/
lemma tower {a p : ℕ} (ha : a % 256 = 128) (hp : p.Prime)
    (big : 10000000000000000 ≤ p) (seed : p ∣ 2 ^ 128 + 1) :
    ∃ U : Finset ℕ, U.card = padicValNat p a ∧
      ∀ r ∈ U, r.Prime ∧ 10000000000000000 ≤ r ∧ r ∣ 2 ^ a + 1 ∧ ¬ r ∣ 2 ^ 128 + 1 ∧
        (p % 3 = 2 → r % 3 = 2) ∧ ∃ j : ℕ, j < padicValNat p a ∧
          orderOf (2 : ZMod r) = 256 * p ^ (j+1) ∧ 256 * p ^ (j+1) ∣ r - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have pos : a ≠ 0 := by omega
  have po := hp.odd_of_ne_two (by omega)
  have ae : a = 128 * (2 * (a / 256) + 1) := by omega
  have one (j : Fin (padicValNat p a)) :
      ∃ r : ℕ, r.Prime ∧ 10000000000000000 ≤ r ∧ r ∣ 2 ^ a + 1 ∧ ¬ r ∣ 2 ^ 128 + 1 ∧
        (p % 3 = 2 → r % 3 = 2) ∧
        orderOf (2 : ZMod r) = 256 * p ^ (j.val+1) ∧ 256 * p ^ (j.val+1) ∣ r - 1 := by
    have old : 2 ^ 128 + 1 ∣ 2 ^ (128 * p ^ j.val) + 1 := by
      rw [pow_mul]
      simpa only [one_pow] using
        (po.pow (n := j.val)).nat_add_dvd_pow_add_pow (2^128 : ℕ) 1
    have lo : 2 ≤ 128 * p ^ j.val := by have := Nat.pow_pos hp.pos (n := j.val); omega
    have hx : 4 ≤ 2 ^ (128 * p ^ j.val) := Nat.pow_le_pow_right (by decide : 0 < 2) lo
    have hx3 : 2 ^ (128 * p ^ j.val) % 3 = 1 := by
      rw [pow_mul, Nat.pow_mod]
      norm_num
    obtain ⟨r,hr,r2,hd,hn,res⟩ := fresh hp ((by decide : 3 ≤ 10000000000000000).trans big) hx (seed.trans old) hx3
      (even_iff_two_dvd.mpr (dvd_pow_self 2 (Nat.ne_of_gt ((by decide : 0 < 2).trans_le lo))))
    rw [← pow_mul, mul_assoc, ← pow_succ] at hd
    have ord := level_order hr r2 hp po hd hn
    let _ : Fact r.Prime := ⟨hr⟩
    have rd : 256 * p ^ (j.val+1) ∣ r - 1 := by
      rw [← ord]
      apply orderOf_dvd_iff_pow_eq_one.mpr
      apply ZMod.pow_card_sub_one_eq_one
      intro h
      have d := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
      exact r2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d)
    have rb := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt : 0 < r - 1)
      ((dvd_pow_self p (Nat.succ_ne_zero j.val)).trans ((dvd_mul_left _ 256).trans rd))
    refine ⟨r,hr,big.trans (rb.trans (Nat.sub_le _ _)),hd.trans ?_,fun h => hn (h.trans old),res,ord,rd⟩
    have pp : p ^ (j.val+1) ∣ a := (padicValNat_dvd_iff_le pos).mpr j.isLt
    have cop := (hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ 128 by
      intro d; exact (not_le.mpr ((by decide : 128 < 10000000000000000).trans_le big)) (Nat.le_of_dvd (by decide : 0 < 128) d))).pow_left (j.val+1)
    obtain ⟨k,hk⟩ := cop.dvd_of_dvd_mul_left (ae ▸ pp : p ^ (j.val+1) ∣ 128 * (2 * (a / 256) + 1))
    have ok : Odd k := (Nat.odd_mul.mp (show Odd (p ^ (j.val+1) * k) by
      rw [← hk]; exact ⟨_, rfl⟩)).2
    have key : a = 128 * p ^ (j.val+1) * k := by rw [mul_assoc, ← hk]; exact ae
    have h := ok.nat_add_dvd_pow_add_pow (2 ^ (128 * p ^ (j.val+1)) : ℕ) 1
    rwa [one_pow, ← pow_mul, ← key] at h
  choose f hf using one
  have inj : Function.Injective f := by
    intro i j he
    have hi := (hf i).2.2.2.2.2.1
    rw [he, (hf j).2.2.2.2.2.1] at hi
    have heq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 256) hi
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (ne_of_lt (Nat.pow_lt_pow_right hp.one_lt (Nat.succ_lt_succ h)) heq.symm).elim
    · exact h
    · exact (ne_of_lt (Nat.pow_lt_pow_right hp.one_lt (Nat.succ_lt_succ h)) heq).elim
  refine ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ inj]; simp, ?_⟩
  intro r hr
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hf i
  exact ⟨h1,h2,h3,h4,h5,i.val,i.isLt,h6⟩

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22

/-- Unlike separate divisibility assertions, this keeps every collision between the
simple components and the component at 2, with full multiplicity. -/
lemma combined {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (T : Finset ℕ)
    (hT : ∀ r ∈ T, r ∈ n.primeFactors ∧ 3 < r ∧ n.factorization r = 1) :
    (2 ^ padicValNat 2 n + 1) * ∏ r ∈ T, (r + 1) ∣ n := by
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hn2,hn.2.ne'⟩
  have m3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,hn3,hn.2.ne'⟩
  have sub : insert 3 (insert 2 T) ⊆ n.primeFactors := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact m3
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact m2
    exact (hT r hr).1
  have h2 : 2 ∉ T := fun h => by have := (hT 2 h).2.1; omega
  have h3 : 3 ∉ insert 2 T := by
    intro h
    have := (hT 3 ((Finset.mem_insert.mp h).resolve_left (by decide))).2.1
    omega
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) sub
  have eqn : ∏ r ∈ T, (1 + r ^ n.factorization r) = ∏ r ∈ T, (r + 1) := by
    exact Finset.prod_congr rfl fun r hr => by rw [(hT r hr).2.2, pow_one, add_comm]
  rw [Finset.prod_insert h3, Finset.prod_insert h2, eqn, prod_eq_two_mul hn,
    Nat.factorization_def _ Nat.prime_two, add_comm 1 (2 ^ padicValNat 2 n)] at hd
  have two : 2 ∣ 1 + 3 ^ n.factorization 3 := by
    obtain ⟨k, hk⟩ := (show Odd (3 : ℕ) by decide).pow (n := n.factorization 3)
    exact ⟨k+1,by omega⟩
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    ((Nat.mul_dvd_mul two (dvd_refl _)).trans hd)

/-- A uniform window using the actual number of elements outside the large tail. -/
lemma window {S : Finset ℕ} (h44 : S.card ≤ 44)
    (thick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (adm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (env : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    let L := S.filter (fun z => 10000000000000000 ≤ z)
    L.card < S.card ∧ ∃ z ∈ S, 2097 * (S.card + 3) ≤ 4 * z ∧
      z ≤ 25005 * (S.card - L.card) := by
  intro L
  have sub : L ⊆ S := Finset.filter_subset _ _
  have lo := sum_inv_gt_25005 thick
  have hi := sum_inv_le_of_adm adm env
  have l44 : (L.card : ℚ) ≤ 44 := by exact_mod_cast (Finset.card_le_card sub).trans h44
  have hlarge : ∑ z ∈ L, (1 / (z : ℚ)) ≤ 44 / 10000000000000000 := by
    calc
      _ ≤ ∑ _z ∈ L, (1 / (10000000000000000 : ℚ)) := by
        refine Finset.sum_le_sum fun z hz => one_div_le_one_div_of_le (by norm_num) ?_
        exact_mod_cast (Finset.mem_filter.mp hz).2
      _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul]; linarith
  have hex : ∃ z ∈ S, z ≤ 25005 * (S.card - L.card) := by
    by_contra! he
    let k := S.card - L.card
    have k44 : (k : ℚ) ≤ 44 := by exact_mod_cast (Nat.sub_le _ _).trans h44
    have hsmall : ∑ z ∈ S \ L, (1 / (z : ℚ)) ≤ (k : ℚ) * (1 / (25005 * k + 1)) := by
      calc
        _ ≤ ∑ _z ∈ S \ L, (1 / (25005 * (k : ℚ) + 1)) := by
          refine Finset.sum_le_sum fun z hz => one_div_le_one_div_of_le (by positivity) ?_
          exact_mod_cast Nat.succ_le_of_lt (he z (Finset.mem_sdiff.mp hz).1)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset sub]
    have hk : (k : ℚ) * (1 / (25005 * k + 1)) ≤ 1 / 25005 - 44 / 10000000000000000 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    rw [← Finset.sum_sdiff sub] at lo
    linarith
  obtain ⟨z,hz,hzu⟩ := hex
  have zp := (adm z hz).1
  have zq : (0 : ℚ) < z := by exact_mod_cast (by omega : 0 < z)
  have hinv : 1 / (z : ℚ) ≤ ∑ y ∈ S, (1 / (y : ℚ)) :=
    Finset.single_le_sum (f := fun y : ℕ => 1 / (y : ℚ)) (fun _ _ => by positivity) hz
  have hb := (mul_le_mul_of_nonneg_left hinv
    (show (0 : ℚ) ≤ S.card + 3 by positivity)).trans hi
  rw [← mul_div_assoc, div_le_div_iff₀ zq (by norm_num)] at hb
  refine ⟨by omega,z,hz,?_,hzu⟩
  rw [mul_one,mul_comm _ (2097 : ℚ)] at hb
  exact_mod_cast hb


/-- Count the two families simultaneously. The first family must lie in the
repeated part. Any member of the second family outside it uses one place in T. -/
lemma budgets {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (ge : ∀ r ∈ S, 2626 ≤ r)
    (h5 : 5 ∣ n) (ha : padicValNat 2 n % 256 = 128)
    (hp16 : 59649589127497217 ^ 16 ∣ n) (hq8 : 5704689200685129054721 ^ 8 ∣ n) :
    let a := padicValNat 2 n
    let p := 59649589127497217
    let q := 5704689200685129054721
    let L := S.filter (fun z => 10000000000000000 ≤ z)
    let T := n.primeFactors.filter (fun r => n.factorization r = 1 ∧ r ∣ 2 ^ a + 1 ∧ 256 * q ∣ r - 1)
    padicValNat p a + 2 ≤ L.card ∧
    padicValNat p a + padicValNat q a + 2 ≤ L.card + T.card := by
  intro a p q L T
  have hp : Nat.Prime p := prime_F7_1
  have hq : Nat.Prime q := prime_F7_2
  have pq : p ≠ q := by decide
  have sp : p ∣ 2 ^ 128 + 1 := by decide
  have sq : q ∣ 2 ^ 128 + 1 := by decide
  have pL : p ∈ L := Finset.mem_filter.mpr ⟨(supp p).mpr
    ⟨hp, by decide, (Nat.pow_dvd_pow _ (by decide : 2 ≤ 16)).trans hp16⟩, by decide⟩
  have qL : q ∈ L := Finset.mem_filter.mpr ⟨(supp q).mpr
    ⟨hq, by decide, (Nat.pow_dvd_pow _ (by decide : 2 ≤ 8)).trans hq8⟩, by decide⟩
  clear hp16 hq8
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by clear * - ha; omega : 1 ≤ padicValNat 2 n)
  obtain ⟨U,cu,hU⟩ := tower ha hp (by decide) sp
  obtain ⟨V,cv,hV⟩ := tower ha hq (by decide) sq
  have simple {r : ℕ} (hr : r.Prime) (rb : 10000000000000000 ≤ r)
      (rd : r ∣ 2 ^ a + 1) (out : r ∉ L) :
      r ∈ n.primeFactors ∧ n.factorization r = 1 ∧ r % 3 ≠ 2 := by
    have rn : r ∣ n := component_divisor hn Nat.prime_two h2
      ((Nat.coprime_primes hr Nat.prime_two).mpr (by omega))
      (by rw [Nat.factorization_def _ Nat.prime_two]; exact rd)
    have one := hr.factorization_pos_of_dvd hn.2.ne' rn
    have n2 : ¬ 2 ≤ n.factorization r := fun h => out (Finset.mem_filter.mpr
      ⟨(supp r).mpr ⟨hr,by omega,(hr.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩,rb⟩)
    have e : n.factorization r = 1 := by omega
    refine ⟨Nat.mem_primeFactors.mpr ⟨hr,rn,hn.2.ne'⟩,e,?_⟩
    intro hres
    have h := excluded_residue_pair (d := 1) hn supp ge hr rn
      (by decide : Nat.Prime 5) (by decide) h5 (by decide) (by omega)
      (by decide : Nat.Prime 3) (by decide) (by decide) (by decide)
      (by rw [pow_one]; omega)
    exact h (by rw [e])
  let W := insert p (insert q U)
  have sub : W ⊆ L := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact pL
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact qL
    obtain ⟨pr,b,d,_,res,_⟩ := hU r hr
    by_contra out
    exact (simple pr b d out).2.2 (res (by decide))
  have subV : V ⊆ L ∪ T := by
    intro r hr
    obtain ⟨pr,b,d,_,_,j,_,_,dv⟩ := hV r hr
    by_cases hin : r ∈ L
    · exact Finset.mem_union_left _ hin
    obtain ⟨mem,e,_⟩ := simple pr b d hin
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,e,d,
      (Nat.mul_dvd_mul (dvd_refl 256) (dvd_pow_self q (Nat.succ_ne_zero j))).trans dv⟩)
  have np : p ∉ U := fun h => (hU p h).2.2.2.1 sp
  have nq : q ∉ U := fun h => (hU q h).2.2.2.1 sq
  have cw : W.card = padicValNat p a + 2 := by
    rw [show W = insert p (insert q U) from rfl, Finset.card_insert_of_notMem
      (show p ∉ insert q U by simp [pq,np]), Finset.card_insert_of_notMem nq, cu]
  have dis : Disjoint W V := by
    refine Finset.disjoint_left.mpr ?_
    intro r hr hv
    obtain ⟨_,_,_,old,_,j,_,ho,_⟩ := hV r hv
    rcases Finset.mem_insert.mp hr with h|hr
    · exact old (h.symm ▸ sp)
    rcases Finset.mem_insert.mp hr with h|hu
    · exact old (h.symm ▸ sq)
    obtain ⟨_,_,_,_,_,i,_,ho',_⟩ := hU r hu
    rw [ho] at ho'
    have he := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 256) ho'
    have hd : p ∣ q ^ (j+1) := he.symm ▸ dvd_pow_self p (Nat.succ_ne_zero i)
    exact pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))
  have sub' : W ∪ V ⊆ L ∪ T := Finset.union_subset (sub.trans Finset.subset_union_left) subV
  have h := (Finset.card_le_card sub').trans (Finset.card_union_le L T)
  rw [Finset.card_union_of_disjoint dis,cw,cv] at h
  have c := Finset.card_le_card sub
  rw [cw] at c
  exact ⟨c, by dsimp [a]; rw [Nat.add_right_comm]; exact h⟩


/-- No simple prime in the progression. The sum of both valuations is at most 41. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let p := 59649589127497217
    let q := 5704689200685129054721
    ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 → 31 ∣ n →
    (∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ a →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) →
    a % 256 = 128 → p ^ 16 ∣ n → n.factorization p % 128 ≠ 64 →
    q ^ 8 ∣ n → n.factorization q % 128 ≠ 64 → (p^15 ∣ a ∨ q^7 ∣ a) →
    let L := S.filter (fun z => 10000000000000000 ≤ z)
    let T := n.primeFactors.filter (fun r => n.factorization r = 1 ∧ r ∣ 2 ^ a + 1 ∧ 256 * q ∣ r - 1)
    L.card < S.card →
    (∃ z ∈ S, 2097 * (S.card + 3) ≤ 4 * z ∧ z ≤ 25005 * (S.card - L.card)) →
    T = ∅ → padicValNat p a + padicValNat q a + 2 ≤ L.card → a ≤ A

/-- Each simple exception participates in a joint divisibility condition. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let p := 59649589127497217
    let q := 5704689200685129054721
    ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 → 31 ∣ n →
    (∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ a →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) →
    a % 256 = 128 → p ^ 16 ∣ n → n.factorization p % 128 ≠ 64 →
    q ^ 8 ∣ n → n.factorization q % 128 ≠ 64 → (p^15 ∣ a ∨ q^7 ∣ a) →
    let L := S.filter (fun z => 10000000000000000 ≤ z)
    let T := n.primeFactors.filter (fun r => n.factorization r = 1 ∧ r ∣ 2 ^ a + 1 ∧ 256 * q ∣ r - 1)
    L.card < S.card →
    (∃ z ∈ S, 2097 * (S.card + 3) ≤ 4 * z ∧ z ≤ 25005 * (S.card - L.card)) →
    T.Nonempty → padicValNat p a + 2 ≤ L.card →
    padicValNat p a + padicValNat q a + 2 ≤ L.card + T.card →
    (2 ^ a + 1) * ∏ r ∈ T, (r + 1) ∣ n → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R2.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn nsq S supp adm env h4 h3 h5 h7 h19 ext h16 r64 h31 small h223 h607 h48 thick
    hmin h44 ge _ ha hp16 p64 hq8 q64 high
  obtain ⟨lt,win⟩ := window h44 thick adm env
  obtain ⟨bp,bpq⟩ := budgets hn supp ge h5 ha hp16 hq8
  let T := n.primeFactors.filter (fun r => n.factorization r = 1 ∧ r ∣ 2 ^ padicValNat 2 n + 1 ∧
    256 * 5704689200685129054721 ∣ r - 1)
  by_cases empty : T = ∅
  · refine le_trans (hA n hn nsq S supp adm env h4 h3 h5 h7 h19 ext h16 r64 h31 small h223 h607 h48
      thick hmin h44 ge ha hp16 p64 hq8 q64 high lt win empty ?_) (le_max_left _ _)
    change _ ≤ _ + T.card at bpq
    rw [empty, Finset.card_empty, Nat.add_zero] at bpq
    exact bpq
  · refine le_trans (hB n hn nsq S supp adm env h4 h3 h5 h7 h19 ext h16 r64 h31 small h223 h607 h48
      thick hmin h44 ge ha hp16 p64 hq8 q64 high lt win (Finset.nonempty_iff_ne_empty.mpr empty)
      bp bpq ?_) (le_max_right _ _)
    apply combined hn (dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans h48)) h3 T
    intro r hr
    obtain ⟨hm,e,_,d⟩ := Finset.mem_filter.mp hr
    have hr2 := (Nat.prime_of_mem_primeFactors hm).one_lt
    have low := Nat.le_of_dvd (Nat.sub_pos_of_lt hr2) d
    exact ⟨hm,lt_of_lt_of_le (by decide : 3 < 256 * 5704689200685129054721)
      (low.trans (Nat.sub_le _ _)),e⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1
