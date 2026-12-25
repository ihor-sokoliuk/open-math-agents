import OMAReductions.R_oeis_a191363_R1_H1_R2

-- Credit: @ihor-sokoliuk
-- The geometric-sum calculation builds on
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a191363.R1.H1.R2.lean

open ArithmeticFunction

namespace OMA.R_oeis_a191363_R1_H1_R2_H1_R2

/-- Each full prime power either leaves an almost-perfect cofactor, or
has a positive integral parameter giving both cofactor identities. -/
def H1 : Prop :=
  ∀ a q e : ℕ, Odd a → q.Prime → Odd q → 0 < e → Nat.Coprime q a →
    sigma 1 (q^e * a) + 2 = 2 * (q^e * a) →
    (e = 1 ∧ q = 2*a+1 ∧ sigma 1 a + 1 = 2*a) ∨
    ∃ g : ℕ, 0 < g ∧ 2*a = g * sigma 1 (q^e) + 2*q ∧
      sigma 1 a = g * q^e + 2*(q-1) ∧ (Even e → 4 ∣ g)

/-- The exceptional prime would be twice an odd almost-perfect square plus one. -/
def H2 : Prop :=
  ∀ a : ℕ, 1 < a → Odd a → IsSquare a →
    4 ∣ a.factorization 3 → 12 ≤ a.factorization 3 →
    (∀ d : ℕ, d ∣ sigma 1 a → d % 8 = 1 ∨ d % 8 = 7) →
    sigma 1 a + 1 = 2*a → ¬ Nat.Prime (2*a+1)

/-- A test simultaneously on every full prime power of the odd number.
The distinguished prime p still has exponent one. -/
def H3 : Prop :=
  ∀ N : ℕ, Odd N → (∃ p m : ℕ, 1 < m ∧ p.Prime ∧ p.Coprime m ∧ N = p*m) →
    (∀ a q e : ℕ, q.Prime → 0 < e → q.Coprime a → N = q^e * a →
      q^e + 2*q + 1 ≤ 2*a ∧ (q^e)^2 < 2*N ∧
      sigma 1 (q^e) ∣ 2*(a-q) ∧ q^e ∣ sigma 1 a - 2*(q-1) ∧
      (Even e → 2*(q^e)^2 < N)) →
    sigma 1 N + 2 ≠ 2*N

/-- The sigma factor for the whole power survives in the divisor sum. -/
lemma sigma_factor_dvd {a q : ℕ} (ha : a ≠ 0) (hq : q.Prime) :
    sigma 1 (q ^ a.factorization q) ∣ sigma 1 a := by
  have h := isMultiplicative_sigma (k := 1) |>.map_mul_of_coprime
    ((Nat.coprime_ordCompl hq ha).pow_left (a.factorization q))
  rw [Nat.ordProj_mul_ordCompl_eq_self] at h
  exact ⟨_, h⟩

private lemma geom_parity {q : ℕ} (ho : Odd q) (e : ℕ) :
    (∑ i ∈ Finset.range e, q^i) % 2 = e % 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp (show Odd (q^e) from ho.pow)]
    omega

lemma exponent_even {a q : ℕ} (ha : Odd a) (hs : Odd (sigma 1 a))
    (hq : q.Prime) (hd : q ∣ a) : Even (a.factorization q) := by
  have ho := hq.odd_of_ne_two (fun h => ha.not_two_dvd_nat (h ▸ hd))
  obtain ⟨b, hb⟩ := sigma_factor_dvd ha.pos.ne' hq
  rw [hb] at hs
  have h := (Nat.odd_mul.mp hs).1
  rw [sigma_one_apply_prime_pow hq, Nat.odd_iff, geom_parity ho] at h
  exact Nat.even_iff.mpr (by omega)

lemma odd_sigma_square {a : ℕ} (ha : Odd a) (hs : Odd (sigma 1 a)) : IsSquare a := by
  have hp : (∏ q ∈ a.primeFactors, q ^ a.factorization q) = a :=
    Nat.prod_factorization_pow_eq_self ha.pos.ne'
  rw [← hp]
  apply Finset.isSquare_prod
  intro q hq
  obtain ⟨hq, hd, _⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨e, he⟩ := exponent_even ha hs hq hd
  exact ⟨q^e, by rw [he, pow_add]⟩

/-- Since twice a is 1 modulo each prime divisor of sigma, 2 is a square
modulo each of those primes. The residue restriction extends to all divisors. -/
lemma divisor_residue {a : ℕ} (ha : IsSquare a) (hs : sigma 1 a + 1 = 2*a)
    (d : ℕ) (hd : d ∣ sigma 1 a) : d % 8 = 1 ∨ d % 8 = 7 := by
  have prime_case (p : ℕ) (hp : p.Prime) (h : p ∣ sigma 1 a) : p % 8 = 1 ∨ p % 8 = 7 := by
    let _ : Fact p.Prime := ⟨hp⟩
    have hne : p ≠ 2 := by intro he; subst p; omega
    apply (ZMod.exists_sq_eq_two_iff hne).mp
    obtain ⟨w, hw⟩ := ha
    have hz : ((sigma 1 a : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff _ _ _).mpr h
    have h1 := congrArg (Nat.cast : ℕ → ZMod p) hs
    rw [Nat.cast_add, Nat.cast_one, hz, zero_add, Nat.cast_mul, Nat.cast_ofNat,
      hw, Nat.cast_mul] at h1
    refine ⟨2*(w : ZMod p), ?_⟩
    linear_combination 2 * h1
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1 : d = 1
    · simp [h1]
    have hp := Nat.minFac_prime h1
    have hmod := prime_case _ hp ((Nat.minFac_dvd d).trans hd)
    obtain ⟨b, hb⟩ := Nat.minFac_dvd d
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hb0 : 0 < b := by by_contra! hn; rw [Nat.eq_zero_of_le_zero hn, mul_zero] at hb; omega
    have blt : b < d := by nlinarith [hp.two_le]
    have hd' : b ∣ sigma 1 a := dvd_trans ⟨d.minFac, by rw [mul_comm]; exact hb⟩ hd
    have hmod' := ih b blt hd'
    rw [hb, Nat.mul_mod]
    rcases hmod with h | h <;> rcases hmod' with h' | h' <;> rw [h, h'] <;> decide

private lemma sigma_three_mod (n : ℕ) :
    (∑ i ∈ Finset.range (2*n+1), 3^i : ℕ) % 8 = (4*n+1) % 8 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      pow_succ 3 (2*n+1)]
    obtain ⟨u, hu⟩ := (show Odd (3 ^ (2*n+1) : ℕ) from (show Odd (3 : ℕ) by decide).pow)
    omega

/-- The special prime forces 3 into the cofactor. Its exponent is a
multiple of four, and the first two multiples introduce forbidden divisors. -/
lemma three_restriction {a : ℕ} (ha : 1 < a) (ho : Odd a) (hs : sigma 1 a + 1 = 2*a)
    (hp : Nat.Prime (2*a+1)) : 4 ∣ a.factorization 3 ∧ 12 ≤ a.factorization 3 := by
  have hso : Odd (sigma 1 a) := Nat.odd_iff.mpr (by omega)
  have hsq := odd_sigma_square ho hso
  have hres := divisor_residue hsq hs
  have h3 : Nat.Prime 3 := by decide
  have h3a : 3 ∣ a := by
    obtain ⟨w, hw⟩ := hsq
    have hm : a % 3 = 0 ∨ a % 3 = 1 := by
      rw [hw, Nat.mul_mod]
      have h := Nat.mod_lt w (by decide : 0 < 3)
      interval_cases w % 3 <;> decide
    by_contra hn
    have hd : 3 ∣ 2*a+1 := by omega
    have := (Nat.dvd_prime hp).mp hd
    omega
  have he := (h3.dvd_iff_one_le_factorization ho.pos.ne').mp h3a
  have hdiv := sigma_factor_dvd ho.pos.ne' h3
  have hm := hres _ hdiv
  rw [sigma_one_apply_prime_pow h3] at hdiv hm
  obtain ⟨u, hu⟩ := exponent_even ho hso h3 h3a
  rw [show a.factorization 3 = 2*u by omega, sigma_three_mod] at hm
  have h4 : 4 ∣ a.factorization 3 := by omega
  refine ⟨h4, ?_⟩
  by_contra! hlt
  rcases (show a.factorization 3 = 4 ∨ a.factorization 3 = 8 by omega) with h | h
  · rw [h] at hdiv
    have hd : 11 ∣ ∑ i ∈ Finset.range (4+1), (3 : ℕ)^i := by norm_num [Finset.sum_range_succ]
    have := hres _ (hd.trans hdiv)
    omega
  · rw [h] at hdiv
    have hd : 13 ∣ ∑ i ∈ Finset.range (8+1), (3 : ℕ)^i := by norm_num [Finset.sum_range_succ]
    have := hres _ (hd.trans hdiv)
    omega

lemma parent_excludes (parent : OMA.R_oeis_a191363_R1_H1_R2.H1)
    (p m : ℕ) (hp : p.Prime) (hm : 1 < m) (ho : Odd (p*m)) (hc : p.Coprime m) :
    sigma 1 (p*m) + 2 ≠ 2*(p*m) := by
  intro hu
  have hsig : sigma 1 p = p+1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (sigma_one_apply_prime_pow (i := 1) hp)
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, hsig] at hu
  have hlt : sigma 1 m < 2*m := by
    by_contra! h
    nlinarith only [hu, Nat.mul_le_mul_left p h, Nat.zero_le (sigma 1 m)]
  let d := 2*m - sigma 1 m
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hsum : d + sigma 1 m = 2*m := by unfold d; omega
  have hlin : d*p = sigma 1 m + 2 := by
    nlinarith only [hu, congrArg (fun z => z*p) hsum]
  have he : (sigma 1 m + 2) / d = p := by rw [← hlin, Nat.mul_div_cancel_left _ hd]
  obtain ⟨hop, hom⟩ := Nat.odd_mul.mp ho
  exact parent m hm hom hd (he.symm ▸ hp) (he.symm ▸ hop) (he.symm ▸ hc) ⟨p, hlin.symm⟩

/-- Both remaining exclusions are necessary. -/
theorem converse (parent : OMA.R_oeis_a191363_R1_H1_R2.H1) : H2 ∧ H3 := by
  constructor
  · intro a ha ho _ _ _ _ hs hp
    have hcop := hp.coprime_iff_not_dvd.mpr fun h =>
      (show a < 2*a+1 by omega).not_ge (Nat.le_of_dvd ho.pos h)
    have hodd : Odd (2*a+1) := ⟨a, rfl⟩
    apply parent_excludes parent _ a hp ha (hodd.mul ho) hcop
    have hsig : sigma 1 (2*a+1) = 2*a+1+1 := by
      simpa [Finset.sum_range_succ, Nat.add_comm] using
        (sigma_one_apply_prime_pow (i := 1) hp)
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsig]
    nlinarith [congrArg (fun z => (2*a+1+1)*z) hs]
  · rintro N ho ⟨p, m, hm, hp, hc, rfl⟩ _
    exact parent_excludes parent _ _ hp hm ho hc

theorem main : H1 → H2 → H3 → OMA.R_oeis_a191363_R1_H1_R2.H1 := by
  intro dichotomy exceptional balanced m hm ho d p hd hp hpo hc hdiv
  have he : d*p = sigma 1 m + 2 := Nat.mul_div_cancel' hdiv
  have hsum : d + sigma 1 m = 2*m := by unfold d at hd ⊢; omega
  have hsig : sigma 1 p = p+1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (sigma_one_apply_prime_pow (i := 1) hp)
  have hu : sigma 1 (p*m) + 2 = 2*(p*m) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, hsig]
    nlinarith only [he, congrArg (fun z => z*p) hsum]
  have hodd : Odd (p*m) := hpo.mul ho
  refine balanced (p*m) hodd ⟨p, m, hm, hp, hc, rfl⟩ ?_ hu
  intro a q e hq heq hcop hN
  rw [hN] at hodd hu ⊢
  obtain ⟨hoq, hoa⟩ := Nat.odd_mul.mp hodd
  have hqo := hq.odd_of_ne_two fun h =>
    hoq.not_two_dvd_nat (h ▸ dvd_pow_self q heq.ne')
  rcases dichotomy a q e hoa hq hqo heq hcop hu with
      ⟨he1, hqa, hs⟩ | ⟨g, hg, hga, hgs, h4⟩
  · have ha : 1 < a := by
      have h2 : 2 ≤ p := hp.two_le
      rw [he1, pow_one, hqa] at hN
      nlinarith [hoa.pos]
    have hsq := odd_sigma_square hoa (Nat.odd_iff.mpr (by omega : sigma 1 a % 2 = 1))
    have hpr : Nat.Prime (2*a+1) := hqa ▸ hq
    obtain ⟨hd4, hlo⟩ := three_restriction ha hoa hs hpr
    exact (exceptional a ha hoa hsq hd4 hlo (divisor_residue hsq hs) hs hpr).elim
  · have hσ : q^e + 1 ≤ sigma 1 (q^e) := by
      rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ]
      have h : (∑ i ∈ Finset.range 1, q^i) ≤ ∑ i ∈ Finset.range e, q^i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono heq)
      simp at h
      omega
    have hl := Nat.le_mul_of_pos_left (sigma 1 (q^e)) hg
    have hq0 := pow_pos hq.pos e
    refine ⟨by omega, ?_, ⟨g, ?_⟩, ⟨g, ?_⟩, ?_⟩
    · nlinarith only [Nat.mul_lt_mul_of_pos_left (show q^e < 2*a by omega) hq0]
    · rw [mul_comm (sigma 1 (q^e)) g]
      omega
    · rw [mul_comm (q^e) g]
      omega
    · intro hev
      have hg4 := Nat.le_of_dvd hg (h4 hev)
      have hi := Nat.mul_le_mul_right (sigma 1 (q^e)) hg4
      nlinarith only [Nat.mul_lt_mul_of_pos_left (show 2*q^e < a by omega) hq0]

end OMA.R_oeis_a191363_R1_H1_R2_H1_R2
