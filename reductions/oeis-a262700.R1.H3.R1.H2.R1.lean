import OMAReductions.R_oeis_a262700_R1_H3_R1

/-!
# Symmetric prime-count tests for odd exponents

Separate the pure-power pair from a pair with a common squarefree residual factor.
The ordinary floor root at the ends of a prime interval uses Nat.findGreatest.
Nat.floorRoot below is instead the root in the divisibility order.
-/

namespace OMA.R_oeis_a262700_R1_H3_R1_H2_R1

/-- Pure pairs. The final alternative permits at most one input if both indices coincide. -/
def H1 : Prop :=
  ∀ p a b : ℕ, p.Prime → 2 < p → 1 < a → a ≤ b →
    (p : ℝ) < 96 * ((a * b : ℕ) : ℝ) ^ 2 * Real.log (12 * ((a * b : ℕ) : ℝ) ^ 2) →
    let R := fun i : ℕ ↦ Nat.findGreatest (fun t : ℕ ↦ t ^ p < Nat.nth Nat.Prime i)
      (Nat.nth Nat.Prime i)
    let k := a ^ p
    let l := b ^ p
    R k = R (k - 1) ∨ R l = R (l - 1) ∨ R l ≤ R (k - 1) + 1

/-- Mixed pairs. For fixed a,b,c,p the two residual divisors run through one divisor list. -/
def H2 : Prop :=
  ∀ p a b c d e : ℕ, p.Prime → 2 < p → 0 < a → 0 < b → 1 < c →
    Squarefree c → d * e = c ^ (p - 2) →
    (p : ℝ) < 96 * ((a * b * c : ℕ) : ℝ) ^ 2 *
      Real.log (12 * ((a * b * c : ℕ) : ℝ) ^ 2) →
    let R := fun i : ℕ ↦ Nat.findGreatest (fun t : ℕ ↦ t ^ p < Nat.nth Nat.Prime i)
      (Nat.nth Nat.Prime i)
    let k := a ^ p * c * d
    let l := b ^ p * c * e
    k < l → R k = R (k - 1) ∨ R l = R (l - 1)

theorem residual_bound {p u r : ℕ} (hp : 0 < p) (hu : 0 < u)
    (he : u = Nat.floorRoot p u ^ p * r) (q : ℕ) : r.factorization q < p := by
  have ha : 0 < Nat.floorRoot p u := Nat.pos_of_ne_zero
    (Nat.floorRoot_ne_zero.mpr ⟨hp.ne', hu.ne'⟩)
  have hr : r ≠ 0 := right_ne_zero_of_mul (show Nat.floorRoot p u ^ p * r ≠ 0 by rw [← he]; exact hu.ne')
  by_cases hq : q.Prime
  · by_contra! h
    have hdiv : (Nat.floorRoot p u * q) ^ p ∣ u := by
      rw [mul_pow]
      exact (mul_dvd_mul_left _ ((hq.pow_dvd_iff_le_factorization hr).mpr h)).trans
        (dvd_of_eq he.symm)
    have hle := Nat.le_of_dvd ha (Nat.pow_dvd_iff_dvd_floorRoot.mp hdiv)
    have hlt := Nat.mul_lt_mul_of_pos_left hq.one_lt ha
    rw [mul_one] at hlt
    omega
  · rwa [Nat.factorization_eq_zero_of_not_prime _ hq]

theorem split_product {p u v z : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hu : 0 < u)
    (hv : 0 < v) (he : u * v = z ^ p) :
    ∃ a b c d e : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ Squarefree c ∧
      z = a * b * c ∧ d * e = c ^ (p - 2) ∧
      u = a ^ p * c * d ∧ v = b ^ p * c * e ∧ (u = v → c = 1) := by
  let a := Nat.floorRoot p u
  let b := Nat.floorRoot p v
  have ha : 0 < a := Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨hp.ne_zero, hu.ne'⟩)
  have hb : 0 < b := Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨hp.ne_zero, hv.ne'⟩)
  obtain ⟨r, hr⟩ : ∃ r, u = a ^ p * r := Nat.floorRoot_pow_dvd
  obtain ⟨s, hs⟩ : ∃ s, v = b ^ p * s := Nat.floorRoot_pow_dvd
  have hr0 : r ≠ 0 := by intro h; rw [h, mul_zero] at hr; omega
  have hs0 : s ≠ 0 := by intro h; rw [h, mul_zero] at hs; omega
  have hprod : (a * b) ^ p * (r * s) = z ^ p := by
    rw [← he, hr, hs, mul_pow]
    ring
  obtain ⟨c, hc⟩ := (Nat.pow_dvd_pow_iff hp.ne_zero).mp
    (show (a * b) ^ p ∣ z ^ p from ⟨r * s, hprod.symm⟩)
  have hc0 : 0 < c := by
    by_contra! h
    rw [hc, show c = 0 by omega, mul_zero, zero_pow hp.ne_zero] at he
    exact (Nat.mul_ne_zero hu.ne' hv.ne') he
  have hrs : r * s = c ^ p := by
    rw [hc, mul_pow (a * b)] at hprod
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hprod
  have hval (q : ℕ) : c.factorization q ≤ 1 ∧ c.factorization q ≤ r.factorization q ∧
      c.factorization q ≤ s.factorization q := by
    have hq := congrArg (fun m : ℕ ↦ m.factorization q) hrs
    simp only [Nat.factorization_mul hr0 hs0, Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul] at hq
    have hrq := residual_bound hp.pos hu hr q
    have hsq := residual_bound hp.pos hv hs q
    have hle : c.factorization q ≤ 1 := by
      by_contra! h
      have h2 := Nat.mul_le_mul_left p (show 2 ≤ c.factorization q by omega)
      omega
    by_cases ht : c.factorization q = 0
    · simp [ht]
    · rw [show c.factorization q = 1 by omega, mul_one] at hq
      omega
  have hsf := (Nat.squarefree_iff_factorization_le_one hc0.ne').mpr fun q ↦ (hval q).1
  have hcr := (Nat.factorization_le_iff_dvd hc0.ne' hr0).mp (fun q ↦ (hval q).2.1)
  have hcs := (Nat.factorization_le_iff_dvd hc0.ne' hs0).mp (fun q ↦ (hval q).2.2)
  have heq (h : u = v) : c = 1 := by
    have hf (q : ℕ) (_hq : q.Prime) : p ∣ u.factorization q := by
      have hh := congrArg (fun t : ℕ ↦ t.factorization q) he
      simp only [Nat.factorization_mul hu.ne' hu.ne', Nat.factorization_pow, Finsupp.add_apply,
        Finsupp.smul_apply, smul_eq_mul, ← h, ← two_mul] at hh
      exact (hp.dvd_mul.mp (show p ∣ 2 * u.factorization q from ⟨_, hh⟩)).resolve_left
        (fun h2 ↦ (not_le.mpr hp2) (Nat.le_of_dvd (by decide) h2))
    obtain ⟨t, ht⟩ := OMA.R_oeis_a262700_R1_H3_R1.eq_power_of_factorization hu.ne' hf
    have hat : a = t := by unfold a; rw [ht, Nat.floorRoot_pow_self hp.ne_zero]
    have hr1 : r = 1 := Nat.eq_of_mul_eq_mul_left (show 0 < a ^ p by positivity)
      (by rw [← hr, mul_one, hat, ← ht])
    exact Nat.eq_one_of_dvd_one (hr1 ▸ hcr)
  obtain ⟨d, rfl⟩ := hcr
  obtain ⟨e, rfl⟩ := hcs
  refine ⟨a, b, c, d, e, ha, hb, hc0, Nat.pos_of_ne_zero (right_ne_zero_of_mul hr0),
    Nat.pos_of_ne_zero (right_ne_zero_of_mul hs0), hsf, hc, ?_, by rw [hr, mul_assoc],
    by rw [hs, mul_assoc], heq⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < c ^ 2 by positivity)
  calc
    _ = c * d * (c * e) := by ring
    _ = c ^ p := hrs
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hp2.le]

/-- An exact inversion of the prime count at a power, with zero-based prime indices. -/
theorem count_endpoint (p x i : ℕ) (hp : 0 < p) :
    x ≤ Nat.findGreatest (fun t : ℕ ↦ t ^ p < Nat.nth Nat.Prime i) (Nat.nth Nat.Prime i)
      ↔ (x ^ p).primeCounting ≤ i := by
  let P := fun t : ℕ ↦ t ^ p < Nat.nth Nat.Prime i
  have h0 : P 0 := by
    unfold P
    rw [zero_pow hp.ne']
    exact (Nat.prime_nth_prime i).pos
  constructor
  · intro h
    have hspec : P (Nat.findGreatest P (Nat.nth Nat.Prime i)) :=
      Nat.findGreatest_spec (Nat.zero_le _) h0
    have hlt : x ^ p < Nat.nth Nat.Prime i := (Nat.pow_le_pow_left h p).trans_lt hspec
    exact Nat.le_nth_of_count_le (Nat.succ_le_of_lt hlt)
  · intro h
    have hlt : x ^ p < Nat.nth Nat.Prime i := by
      by_contra! hn
      have hu := Nat.monotone_primeCounting hn
      have hh : (Nat.nth Nat.Prime i).primeCounting = i + 1 :=
        Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime i
      omega
    exact Nat.le_findGreatest ((Nat.le_self_pow hp.ne' x).trans hlt.le) hlt

theorem hit_interval (p x k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    let R := fun i : ℕ ↦ Nat.findGreatest (fun t : ℕ ↦ t ^ p < Nat.nth Nat.Prime i)
      (Nat.nth Nat.Prime i)
    (x ^ p).primeCounting = k ↔ R (k - 1) < x ∧ x ≤ R k := by
  intro R
  rw [← not_le, show x ≤ R (k - 1) ↔ _ from count_endpoint p x _ hp,
    show x ≤ R k ↔ _ from count_endpoint p x _ hp]
  omega

theorem root_cutoff (p x y z : ℕ) (hx : 2 ≤ x) (hy : x < y)
    (hs : (x * y) ^ 2 ≤ 36 * z ^ 3)
    (hcut : (p : ℝ) < 16 * (x * y : ℝ) * Real.log (2 * (x * y : ℝ))) :
    (p : ℝ) < 96 * (z : ℝ) ^ 2 * Real.log (12 * (z : ℝ) ^ 2) := by
  have hx0 : 0 < x := by omega
  have hy0 : 0 < y := by omega
  have hz : 0 < z := by
    by_contra! hz
    have hxy : 0 < x * y := by positivity
    rw [show z = 0 by omega] at hs
    norm_num at hs
    omega
  have hz' : z ^ 3 ≤ z ^ 4 := Nat.pow_le_pow_right hz (by decide)
  have hu : x * y ≤ 6 * z ^ 2 := by
    by_contra! h
    have hb := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    nlinarith only [hb, hs, hz']
  have hb : (x : ℝ) * y ≤ 6 * (z : ℝ) ^ 2 := by exact_mod_cast hu
  have hxy : 1 ≤ (x : ℝ) * y := by
    exact_mod_cast (show 1 ≤ x * y from Nat.mul_pos hx0 hy0)
  have hlog := Real.log_nonneg (show 1 ≤ 2 * (x * y : ℝ) by linarith)
  exact hcut.trans_le (mul_le_mul (by linarith) (Real.log_le_log (by positivity)
    (by linarith)) hlog (by positivity))

theorem main : H1 → H2 → OMA.R_oeis_a262700_R1_H3_R1.H2 := by
  intro hpure hmixed z p x y hp hp2 hx hxy hs hcut u b hdiv he
  let v := (y ^ p).primeCounting
  have hu2 : 2 ≤ u := by
    apply (by decide : 2 ≤ Nat.primeCounting (2 ^ 3)).trans
    exact Nat.monotone_primeCounting
      ((Nat.pow_le_pow_left hx 3).trans (Nat.pow_le_pow_right (by omega) hp2))
  have huv : u ≤ v := Nat.monotone_primeCounting (Nat.pow_le_pow_left hxy.le p)
  have hu : 0 < u := by omega
  have hv : 0 < v := by omega
  have hprod : u * v = z ^ p := by
    unfold v
    rw [he, ← mul_assoc, Nat.mul_div_cancel' (show u ∣ b ^ p from Nat.dvd_ceilRoot_pow hp.ne_zero),
      ← mul_pow, Nat.mul_div_cancel' hdiv]
  have hc := root_cutoff p x y z hx hxy hs hcut
  obtain ⟨a, f, c, d, e, ha, hf, hc0, hd, he0, hsf, hz, hde, hleft, hright, hdiag⟩ :=
    split_product hp hp2 hu hv hprod
  rw [hz] at hc
  let R := fun i : ℕ ↦ Nat.findGreatest (fun t : ℕ ↦ t ^ p < Nat.nth Nat.Prime i)
      (Nat.nth Nat.Prime i)
  have hxi : R (u - 1) < x ∧ x ≤ R u := (hit_interval p x u hp.pos hu).mp rfl
  have hyi : R (v - 1) < y ∧ y ≤ R v := (hit_interval p y v hp.pos hv).mp rfl
  by_cases hc1 : c = 1
  · subst c
    rw [one_pow] at hde
    have hd1 : d = 1 := Nat.eq_one_of_dvd_one ⟨e, hde.symm⟩
    subst d
    rw [one_mul] at hde
    subst e
    simp only [mul_one] at hleft hright hc
    have ha1 : 1 < a := by
      by_contra! h
      rw [show a = 1 by omega, one_pow] at hleft
      omega
    have haf : a ≤ f := by
      by_contra! h
      have hlt := Nat.pow_lt_pow_left h hp.ne_zero
      omega
    have hbad : R (a ^ p) = R (a ^ p - 1) ∨ R (f ^ p) = R (f ^ p - 1) ∨
        R (f ^ p) ≤ R (a ^ p - 1) + 1 := hpure p a f hp hp2 ha1 haf hc
    rw [← hleft, ← hright] at hbad
    omega
  · have hlt : a ^ p * c * d < f ^ p * c * e := by
      rw [← hleft, ← hright]
      exact lt_of_le_of_ne huv (fun h ↦ hc1 (hdiag h))
    have hbad : R (a ^ p * c * d) = R (a ^ p * c * d - 1) ∨
        R (f ^ p * c * e) = R (f ^ p * c * e - 1) :=
      hmixed p a f c d e hp hp2 ha hf (by omega) hsf hde hc hlt
    rw [← hleft, ← hright] at hbad
    omega

end OMA.R_oeis_a262700_R1_H3_R1_H2_R1

