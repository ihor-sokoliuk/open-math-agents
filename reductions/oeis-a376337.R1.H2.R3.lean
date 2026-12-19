import OMAReductions.R_oeis_a376337_R1

/-!
# Congruence restrictions on composite terms of A376337

For an odd prime power p^a use the order 2a of p modulo p^a+1 to
obtain restrictions on the exponent alone. For twice a prime power,
test all prime factors of the successor against their complementary factors.
The starting classification uses the cited upstream R1 and R2 arguments.
The order, exponent sieve, cofactor test and square-divisor lift are new here.
-/

namespace OMA.R_oeis_a376337_R1_H2_R3

open OMA.S_oeis_a376337

/-- No positive power up to a returns to 1, and the order divides 2a. -/
theorem twice_exponent {p a : ℕ} (hp : 1 < p) (ha : 0 < a) :
    2*a ∣ (p^a+1).totient := by
  let n := p^a+1
  have pp : 0 < p := by omega
  have hn : 1 < n := by unfold n; have := pow_pos pp a; omega
  have hco : p.Coprime n := by
    have h := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (p^a))
    exact Nat.Coprime.of_dvd_left (dvd_pow_self _ ha.ne') h
  let d := orderOf (p : ZMod n)
  have he : d ∣ n.totient := by
    apply orderOf_dvd_of_pow_eq_one
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hco)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos he (Nat.totient_pos.mpr (by omega))
  have hdiv : d ∣ 2*a := by
    apply orderOf_dvd_of_pow_eq_one
    have h : (p : ZMod n)^a + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using
        (ZMod.natCast_eq_zero_iff (p^a+1) n).mpr (dvd_refl n)
    rw [mul_comm, pow_mul, show (p : ZMod n)^a = -1 by linear_combination h]
    norm_num
  have hgt : a < d := by
    by_contra! hle
    have h1 : (p^d) % n = 1 % n := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      rw [Nat.cast_pow, Nat.cast_one]
      exact pow_orderOf_eq_one _
    have hlt : p^d < n := Nat.lt_succ_of_le (Nat.pow_le_pow_right pp hle)
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hn] at h1
    exact (ne_of_gt (one_lt_pow₀ hp hd.ne')) h1
  obtain ⟨b, hb⟩ := hdiv
  have h1 : b = 1 := by
    have h2 : b < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left d h
      omega
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, mul_zero] at hb
      omega
    · omega
  rw [h1, mul_one] at hb
  rw [hb]
  exact he

/-- Any odd prime divisor d of the exponent imposes a root condition with
exponent (a-1) mod (d-1), depending on the exponent class alone. -/
theorem residue_test {p a d : ℕ} (hp : 1 < p) (ha : 1 < a)
    (h : 4*a ∣ p^(a-1)*(p-1)+2) (hd : d.Prime) (hodd : 2 < d) (hda : d ∣ a) :
    (p : ZMod d) ^ ((a-1) % (d-1)) * (p-1) + 2 = 0 := by
  have hdv := dvd_trans (dvd_mul_of_dvd_right hda 4) h
  have hc : p.Coprime d := by
    apply Nat.Coprime.symm
    apply hd.coprime_iff_not_dvd.mpr
    intro hpd
    have h1 : d ∣ p^(a-1)*(p-1) :=
      dvd_mul_of_dvd_left (hpd.trans (dvd_pow_self _ (by omega))) _
    exact (not_le.mpr hodd) (Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_right h1).mp hdv))
  have hr := Nat.pow_totient_mod (k:=a-1) hd.one_lt hc
  rw [Nat.totient_prime hd] at hr
  have hpow := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hr
  push_cast at hpow
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdv
  push_cast [Nat.cast_sub (show 1 ≤ p by omega)] at hz
  rw [← hpow]
  exact hz

theorem exponent_sieve {p a : ℕ} (hp : 1 < p) (ha : 1 < a) (he : Even a)
    (h : 4*a ∣ p^(a-1)*(p-1)+2) :
    ¬ 3 ∣ a ∧ a % 110 ≠ 66 ∧ a % 110 ≠ 88 ∧ a % 272 ≠ 68 ∧ a % 272 ≠ 136 := by
  obtain ⟨b, hb⟩ := he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h3
    have ht := residue_test hp ha h Nat.prime_three (by decide) h3
    rw [show (a-1) % (3-1) = 1 by omega] at ht
    exact (by decide +kernel : ∀ x : ZMod 3, x^1*(x-1)+2 ≠ 0) _ ht
  · intro h66
    have ht := residue_test hp ha h (by decide : Nat.Prime 11) (by decide) (by omega)
    rw [show (a-1) % (11-1) = 5 by omega] at ht
    exact (by decide +kernel : ∀ x : ZMod 11, x^5*(x-1)+2 ≠ 0) _ ht
  · intro h88
    have ht := residue_test hp ha h (by decide : Nat.Prime 11) (by decide) (by omega)
    rw [show (a-1) % (11-1) = 7 by omega] at ht
    exact (by decide +kernel : ∀ x : ZMod 11, x^7*(x-1)+2 ≠ 0) _ ht
  · intro h68
    have ht := residue_test hp ha h (by decide : Nat.Prime 17) (by decide) (by omega)
    rw [show (a-1) % (17-1) = 3 by omega] at ht
    exact (by decide +kernel : ∀ x : ZMod 17, x^3*(x-1)+2 ≠ 0) _ ht
  · intro h136
    have ht := residue_test hp ha h (by decide : Nat.Prime 17) (by decide) (by omega)
    rw [show (a-1) % (17-1) = 7 by omega] at ht
    exact (by decide +kernel : ∀ x : ZMod 17, x^7*(x-1)+2 ≠ 0) _ ht

/-- The cofactor test for the twice-prime-power branch. The quotient is odd,
so this also specifies the exact power of two carried by the right side. -/
theorem cofactor_test {p a q r : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (ha : 0 < a)
    (he : p^(a-1)*(p-1)+2 = 2 * (2*p^a+1).totient)
    (hq : q.Prime) (hr : q*r = 2*p^a+1) :
    ∃ u : ℕ, (p-1)*r + 3*p+1 = 2*(q-1)*(2*u+1) := by
  let n := 2*p^a+1
  have hqφ : q-1 ∣ n.totient := by
    rw [← Nat.totient_prime hq]
    exact Nat.totient_dvd_of_dvd ⟨r, hr.symm⟩
  obtain ⟨m, hm⟩ := hqφ
  have H : 4*p*n.totient = (p-1)*n + 3*p + 1 := by
    change p^(a-1)*(p-1)+2 = 2*n.totient at he
    have hh : n = 2*(p^(a-1)*p)+1 := by
      unfold n
      rw [← pow_succ, Nat.sub_add_cancel ha]
    have hpred := Nat.sub_add_cancel hp.one_le
    calc
      _ = 2*p*(2*n.totient) := by ring
      _ = 2*p*(p^(a-1)*(p-1)+2) := by rw [he]
      _ = _ := by rw [hh]; nlinarith only [hpred]
  have hh : (q-1) * (4*p*m) = (q-1) * ((p-1)*r) + ((p-1)*r + 3*p+1) := by
    calc
      _ = 4*p*n.totient := by rw [hm]; ring
      _ = _ := by
        rw [H, show n = q*r from hr.symm]
        have hpred := Nat.sub_add_cancel hq.one_le
        nlinarith only [congrArg (fun z => z*((p-1)*r)) hpred]
  have hle : (p-1)*r ≤ 4*p*m := Nat.le_of_mul_le_mul_left
    (show (q-1)*((p-1)*r) ≤ (q-1)*(4*p*m) by omega) (by have := hq.one_lt; omega)
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hle
  rw [hz, Nat.mul_add] at hh
  have hodd : Odd r := (show Odd (2*p^a+1) from ⟨p^a,rfl⟩).of_dvd_nat ⟨q, by rw [← hr, mul_comm]⟩
  obtain ⟨v,hv⟩ := hodd
  obtain ⟨t, ht⟩ : ∃ t, p-1 = 4*t+2 := ⟨p/4, by omega⟩
  have heq : (p-1)*r = 4*(t*r+v)+2 := by rw [ht, hv]; ring
  rw [heq, Nat.mul_assoc 4] at hz
  obtain ⟨u,hu⟩ : ∃ u, z = 4*u+2 := ⟨z/4, by omega⟩
  refine ⟨u, ?_⟩
  calc
    _ = (q-1)*z := by omega
    _ = _ := by rw [hu]; ring

theorem repeat_linear {p a d : ℕ} (hp : p.Prime) (ha : 0 < a)
    (he : p^(a-1)*(p-1)+2 = 2 * (2*p^a+1).totient)
    (hd : d^2 ∣ 2*p^a+1) : d ∣ 3*p+1 := by
  let n := 2*p^a+1
  have hd0 := Nat.pos_of_dvd_of_pos hd (by omega)
  have hpos : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hd0)
  have hdφ : d ∣ n.totient := by
    have hh := Nat.totient_gcd_mul_totient_mul d d
    rw [Nat.gcd_self, Nat.mul_assoc] at hh
    have hp' := Nat.totient_pos.mpr hpos
    have h2 := Nat.eq_of_mul_eq_mul_left hp' hh
    apply dvd_trans _ (Nat.totient_dvd_of_dvd hd)
    rw [pow_two, h2]
    exact dvd_mul_left _ _
  have hdN : d ∣ n := (dvd_pow_self d (by decide : 2 ≠ 0)).trans hd
  have H : 4*p*n.totient = (p-1)*n + (3*p + 1) := by
    change p^(a-1)*(p-1)+2 = 2*n.totient at he
    have hh : n = 2*(p^(a-1)*p)+1 := by
      unfold n
      rw [← pow_succ, Nat.sub_add_cancel ha]
    have hpred := Nat.sub_add_cancel hp.one_le
    calc
      _ = 2*p*(2*n.totient) := by ring
      _ = 2*p*(p^(a-1)*(p-1)+2) := by rw [he]
      _ = _ := by rw [hh]; nlinarith only [hpred]
  apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hdN (p-1))).mp
  rw [← H]
  exact dvd_mul_of_dvd_right hdφ _

/-- A first-order expansion valid for square-zero increments. -/
theorem binomial_lift {R : Type} [CommRing R] (z : R) (hz : z^2 = 0) (a : ℕ) :
    (z-1)^a = (-1 : R)^a * (1 - (a : R)*z) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, ih, pow_succ, Nat.cast_succ]
    linear_combination -((-1 : R)^a) * (a : R) * hz

theorem repeat_lift {p a d : ℕ} (hp : p.Prime) (ha : 0 < a)
    (he : p^(a-1)*(p-1)+2 = 2 * (2*p^a+1).totient)
    (hd : d^2 ∣ 2*p^a+1) :
    d ∣ 3*p+1 ∧ (d : ℤ)^2 ∣
      3^a + 2*(-1)^a * (1 - (a : ℤ)*(3*p+1)) := by
  have h := repeat_linear hp ha he hd
  refine ⟨h, ?_⟩
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (d^2)).mp
  have hr := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow_of_dvd h 2)
  push_cast at hr hh ⊢
  have hpow := binomial_lift _ hh a
  rw [add_sub_cancel_right, mul_pow] at hpow
  rw [mul_assoc 2, ← hpow]
  linear_combination (3 : ZMod (d^2))^a * hr
-- Prime-power shape from reductions/oeis-a376337.R1.H2.R1.lean by @jknollm,
-- based on the classification of @mattk7, note #499055.
private theorem term_eq {n : ℕ} (hn : IsTerm n) :
    n.totient + 2 = 2 * (n+1).totient := by
  have he : ((n.totient + 2 : ℕ) : ℚ) = ((2 * (n+1).totient : ℕ) : ℚ) := by
    push_cast
    linarith [hn.2]
  exact_mod_cast he

private theorem no_four_dvd {n : ℕ} (hn : IsTerm n) (hn2 : 2 < n) :
    ¬ 4 ∣ n.totient := by
  rintro ⟨c, hc⟩
  obtain ⟨d, hd⟩ := (Nat.totient_even (show 2 < n+1 by omega)).two_dvd
  have he := term_eq hn
  omega

private theorem odd_of_prime_dvd_odd {p m : ℕ} (hp : p.Prime) (hm : Odd m) (hpm : p ∣ m) :
    Odd p := by
  rcases hp.eq_two_or_odd with h | h
  · exact (hm.not_two_dvd_nat (h ▸ hpm)).elim
  · exact Nat.odd_iff.mpr h

private theorem odd_part_shape {m : ℕ} (hm : 1 < m) (ho : Odd m)
    (hφ : ¬ 4 ∣ m.totient) :
    ∃ p r : ℕ, p.Prime ∧ p%4 = 3 ∧ 0 < r ∧ m = p^r := by
  have hUnique : ∃! p : ℕ, p.Prime ∧ p ∣ m := by
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpd : m.minFac ∣ m := Nat.minFac_dvd m
    refine ⟨m.minFac, ⟨hp, hpd⟩, ?_⟩
    rintro q ⟨hq, hqd⟩
    by_contra hne
    have hcop := (Nat.coprime_primes hq hp).mpr hne
    have hmul := hcop.mul_dvd_of_dvd_of_dvd hqd hpd
    have hdiv := Nat.totient_dvd_of_dvd hmul
    rw [Nat.totient_mul hcop] at hdiv
    have hq2 : 2 ∣ q.totient := (Nat.totient_even (by
      have hqOdd := odd_of_prime_dvd_odd hq ho hqd
      have hqge := hq.two_le
      obtain ⟨s, hs⟩ := hqOdd
      omega)).two_dvd
    have hp2 : 2 ∣ m.minFac.totient := (Nat.totient_even (by
      have hpOdd := odd_of_prime_dvd_odd hp ho hpd
      have hpge := hp.two_le
      obtain ⟨s, hs⟩ := hpOdd
      omega)).two_dvd
    exact hφ ((mul_dvd_mul hq2 hp2).trans hdiv)
  obtain ⟨p, r, hp, hr, hpr⟩ := (isPrimePow_nat_iff m).mp
    (isPrimePow_iff_unique_prime_dvd.mpr hUnique)
  have hd : p ∣ m := by rw [← hpr]; exact dvd_pow_self _ hr.ne'
  have hpo := Nat.odd_iff.mp (odd_of_prime_dvd_odd hp ho hd)
  have hnot : ¬ 4 ∣ p-1 := by
    intro h4
    apply hφ
    exact h4.trans (by
      rw [← hpr, Nat.totient_prime_pow hp hr]
      exact dvd_mul_left _ _)
  have hpge := hp.two_le
  refine ⟨p, r, hp, ?_, hr, hpr.symm⟩
  omega

private theorem term_shape {n : ℕ} (hn : IsTerm n) (hn2 : 2 < n) :
    ∃ p r : ℕ, p.Prime ∧ p%4 = 3 ∧ 0 < r ∧ (n = p^r ∨ n = 2*p^r) := by
  have hφ := no_four_dvd hn hn2
  have hn8 : ¬ 8 ∣ n := by
    intro hd
    have h := Nat.totient_dvd_of_dvd hd
    have hval : Nat.totient 8 = 4 := by decide
    exact hφ (hval ▸ h)
  obtain ⟨e, m, hmo, hm⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  have he : e ≤ 2 := by
    by_contra! h3
    have hpow : 8 ∣ 2^e := by
      change 2^3 ∣ 2^e
      exact pow_dvd_pow 2 h3
    exact hn8 (hpow.trans (hm ▸ dvd_mul_right (2^e) m))
  have hneq4 : n ≠ 4 := by
    rintro rfl
    have h := term_eq hn
    have h4 : Nat.totient 4 = 2 := by decide
    have h5 : Nat.totient (4+1) = 4 := by decide
    omega
  interval_cases e
  · simp at hm
    obtain ⟨p, r, hp, hp4, hr, hpr⟩ := odd_part_shape (by omega) hmo (hm ▸ hφ)
    exact ⟨p, r, hp, hp4, hr, Or.inl (hm.trans hpr)⟩
  · simp at hm
    have hφm : n.totient = m.totient := by rw [hm, Nat.totient_two_mul_of_odd hmo]
    rw [hφm] at hφ
    obtain ⟨p, r, hp, hp4, hr, hpr⟩ := odd_part_shape (by omega) hmo hφ
    exact ⟨p, r, hp, hp4, hr, Or.inr (hm.trans (congrArg (2 * ·) hpr))⟩
  · have hm' : n = 4*m := hm
    have hm1 : 1 < m := by omega
    have hcop := (Nat.coprime_two_left.mpr hmo).pow_left 2
    have he : n.totient = 2*m.totient := by
      rw [hm, Nat.totient_mul hcop]
      congr
    rw [he] at hφ
    have h2m := (Nat.totient_even (show 2 < m by
      obtain ⟨j, hj⟩ := hmo
      omega)).two_dvd
    exact (hφ (mul_dvd_mul (dvd_refl 2) h2m)).elim

-- The odd-exponent argument below is from reductions/oeis-a376337.R1.H2.R2.lean
-- by @ordinarybob, incorporating the earlier notes #499055 and #517929.
private theorem expansion {prime : ℕ} (oddness : Odd prime) (half : ℕ) :
    ∃ multiplier : ℕ, prime ^ (half + half) = 1 + 2 * (prime + 1) * multiplier := by
  obtain ⟨offset, representation⟩ := oddness
  have square : prime * prime = 1 + 2 * (prime + 1) * offset := by rw [representation]; ring
  induction half with
  | zero => exact ⟨0, by simp⟩
  | succ half induction =>
    obtain ⟨old, previous⟩ := induction
    refine ⟨old + offset + 2 * (prime + 1) * offset * old, ?_⟩
    rw [show half + 1 + (half + 1) = (half + half) + 2 by omega, pow_add, previous, pow_two, square]
    ring

private theorem odd_exponent_excluded {prime depth : ℕ} (primality : prime.Prime) (oddness : Odd prime)
    (evenDepth : Even depth) (positiveDepth : 0 < depth)
    (equation : (prime ^ (depth + 1)).totient + 2 = 2 * (prime ^ (depth + 1) + 1).totient) : False := by
  obtain ⟨half, twice⟩ := evenDepth
  obtain ⟨multiplier, expansionEq⟩ := expansion oddness half
  rw [← twice] at expansionEq
  have above : 1 < prime ^ depth := one_lt_pow₀ primality.one_lt positiveDepth.ne'
  have nonzero : 0 < multiplier := by
    by_contra nonpos
    have zero : multiplier = 0 := by omega
    have equal : prime ^ depth = 1 := by rw [expansionEq, zero]; ring
    omega
  obtain ⟨order, oddPart, oddPartParity, split⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : prime + 1 ≠ 0)
  cases order with
  | zero =>
    simp at split
    obtain ⟨left, leftEq⟩ := oddPartParity
    obtain ⟨right, rightEq⟩ := oddness
    omega
  | succ order =>
    let rest := oddPart * (1 + 2 * prime * multiplier)
    have oddRest : Odd rest := oddPartParity.mul ⟨prime * multiplier, by ring⟩
    have restLarge : 2 < rest := by
      have first := oddPartParity.pos
      have second := primality.two_le
      have size : 2 < 1 + 2 * prime * multiplier := by nlinarith [Nat.mul_le_mul second nonzero]
      exact size.trans_le (Nat.le_mul_of_pos_left _ first)
    have successorEq : prime ^ (depth + 1) + 1 = 2 ^ (order + 1) * rest := by
      calc
        _ = (prime + 1) * (1 + 2 * prime * multiplier) := by rw [pow_succ, expansionEq]; ring
        _ = _ := by rw [split]; dsimp [rest]; ring
    have decrement : prime - 1 + 1 = prime := Nat.sub_add_cancel primality.one_le
    have leftEq : prime ^ depth * (prime - 1) + 2 = 2 ^ (order + 1) * (oddPart * (1 + 2 * (prime - 1) * multiplier)) := by
      calc
        _ = (prime + 1) * (1 + 2 * (prime - 1) * multiplier) := by rw [expansionEq]; nlinarith
        _ = _ := by rw [split]; ring
    rw [Nat.totient_prime_pow_succ primality, leftEq, successorEq,
      Nat.totient_mul (oddRest.coprime_two_left.pow_left _), Nat.totient_prime_pow_succ Nat.prime_two] at equation
    have normalized : 2 ^ (order + 1) * (oddPart * (1 + 2 * (prime - 1) * multiplier)) = 2 ^ (order + 1) * rest.totient := by
      calc
        _ = _ := equation
        _ = _ := by rw [pow_succ]; ring
    have restEq := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (order + 1)) normalized
    have oddTotient : Odd rest.totient := restEq ▸ oddPartParity.mul ⟨(prime - 1) * multiplier, by ring⟩
    exact (Nat.not_odd_iff_even.mpr (Nat.totient_even restLarge)) oddTotient


private theorem factor_deficit {q : ℕ} (hq : q.Prime) (r : ℕ) :
    (q*r).totient + r ≤ q*r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases Nat.eq_zero_or_pos r with hr | hr
    · simp [hr]
    by_cases hd : q ∣ r
    · rw [Nat.totient_mul_of_prime_of_dvd hq hd]
      obtain ⟨b, hb⟩ := hd
      have hb0 : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ hr : 0 < q*b)
      have hlt : b < r := by nlinarith [Nat.mul_le_mul_right b hq.two_le]
      have hm := Nat.mul_le_mul_left q (ih b hlt)
      rw [← hb, Nat.mul_add, ← hb] at hm
      exact hm
    · rw [Nat.totient_mul_of_prime_of_not_dvd hq hd]
      nlinarith [Nat.mul_le_mul_left (q-1) (Nat.totient_le r),
        congrArg (fun t => t*r) (Nat.sub_add_cancel hq.one_le)]

/-- For the square case the deficit of the odd companion is smaller than
either factor in a nontrivial factorization with least prime on the left. -/
private theorem square_case {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (h : IsTerm (p^2)) : p^2 = 9 := by
  let m := (p^2+1)/2
  have hhalf : p^2+1 = 2*m ∧ Odd m := by
    obtain ⟨s, hs⟩ := ho
    have h1 : p^2+1 = 2*(2*(s^2+s)+1) := by rw [hs]; ring
    unfold m
    exact ⟨by omega, s^2+s, by omega⟩
  obtain ⟨hm, hodd⟩ := hhalf
  have hmin : 1 < m := by nlinarith [hp.two_le]
  have he := term_eq h
  rw [Nat.totient_prime_pow hp (by decide : 0 < 2), hm, Nat.totient_two_mul_of_odd hodd] at he
  have hgap : 2*m.totient + p = 2*m+1 := by
    norm_num at he
    nlinarith [congrArg (fun t => t*p) (Nat.sub_add_cancel hp.one_le)]
  have hpr : m.Prime := by
    by_contra hn
    let q := m.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    obtain ⟨r,hr⟩ : q ∣ m := Nat.minFac_dvd m
    have hqr : q ≤ r := by
      have hh : q^2 ≤ m := Nat.minFac_sq_le_self (by omega : 0 < m) hn
      rw [hr, pow_two] at hh
      exact Nat.le_of_mul_le_mul_left hh hq.pos
    have hupper : m.totient + r ≤ m := by
      rw [hr]
      exact factor_deficit hq r
    have hsmall : 2*r < p := by omega
    nlinarith [Nat.mul_le_mul_right r hqr]
  rw [Nat.totient_prime hpr] at hgap
  have : p = 3 := by omega
  rw [this]
  norm_num

/-- The odd prime power must pass the exponent conditions and the full
divisibility by four times its exponent. -/
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → p % 4 = 3 → Even a → 4 ≤ a →
    ¬ (3 ∣ a) → a % 110 ≠ 66 → a % 110 ≠ 88 → a % 272 ≠ 68 → a % 272 ≠ 136 →
    4*a ∣ p^(a-1)*(p-1)+2 →
    p^(a-1)*(p-1)+2 ≠ 2*(p^a+1).totient

/-- Twice a prime power, after the prime-cofactor test and all square-divisor lifts. -/
def H2 : Prop :=
  ∀ p a : ℕ, p.Prime → p % 4 = 3 → 0 < a →
    (∀ q r : ℕ, q.Prime → q*r = 2*p^a+1 →
      ∃ u : ℕ, (p-1)*r + 3*p+1 = 2*(q-1)*(2*u+1)) →
    (∀ d : ℕ, d^2 ∣ 2*p^a+1 →
      d ∣ 3*p+1 ∧ (d : ℤ)^2 ∣ 3^a + 2*(-1)^a * (1 - (a : ℤ)*(3*p+1))) →
    p^(a-1)*(p-1)+2 ≠ 2*(2*p^a+1).totient

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1.H2 := by
  intro hone htwo n hn hnp
  have hn2 : 2 < n := by
    by_contra! hle
    have hpos := hn.1
    interval_cases n
    · have h := term_eq hn
      exact (by decide : Nat.totient 1 + 2 ≠ 2 * Nat.totient (1+1)) h
    · exact hnp Nat.prime_two
  obtain ⟨p, a, hp, hp4, ha, hshape⟩ := term_shape hn hn2
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  rcases hshape with rfl | rfl
  · have hlarge : 1 < a := by
      by_contra! h
      exact hnp (by rw [show a = 1 by omega, pow_one]; exact hp)
    by_cases ht : a = 2
    · subst a
      exact square_case hp hodd hn
    rcases Nat.even_or_odd a with he | ho
    · have heq := term_eq hn
      rw [Nat.totient_prime_pow hp ha] at heq
      have hd : 4*a ∣ p^(a-1)*(p-1)+2 := by
        rw [heq, show 4*a = 2*(2*a) by ring]
        exact mul_dvd_mul_left 2 (twice_exponent hp.one_lt ha)
      obtain ⟨h3,h66,h88,h68,h136⟩ := exponent_sieve hp.one_lt hlarge he hd
      have h4 : 4 ≤ a := by obtain ⟨b,hb⟩ := he; omega
      exact (hone p a hp hp4 he h4 h3 h66 h88 h68 h136 hd heq).elim
    · have heq := term_eq hn
      have he : Even (a-1) := by obtain ⟨b,hb⟩ := ho; exact ⟨b,by omega⟩
      exact (odd_exponent_excluded hp hodd he (by omega) (by
        rw [Nat.sub_add_cancel ha]; exact heq)).elim
  · have heq := term_eq hn
    rw [Nat.totient_two_mul_of_odd hodd.pow, Nat.totient_prime_pow hp ha] at heq
    exact (htwo p a hp hp4 ha (fun _ _ => cofactor_test hp hp4 ha heq)
      (fun _ => repeat_lift hp ha heq) heq).elim

end OMA.R_oeis_a376337_R1_H2_R3

