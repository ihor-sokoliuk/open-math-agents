import OMAReductions.R_OeisA76495_conjecture_R1

-- Credit: @ihor-sokoliuk

/-! # Reconstruct the largest prime power from the smaller-prime part

All arithmetic in the remaining test uses m and prime factors of σ(m)−5.
There is no search over exponents or over the quotient of the divisor sum. -/

open Finset ArithmeticFunction

namespace OMA.R_OeisA76495_conjecture_R1_H2_R2

/-- A telescoping bound for integers with a restricted prime support. -/
def H1 : Prop :=
  ∀ m p : ℕ, m ≠ 0 → 2 ≤ p → (∀ q ∈ m.primeFactors, q < p) →
    sigma 1 m ≤ (p - 1) * m

/-- Each fixed smaller-prime part gives only a finite list of tests.
Here r is the positive residue of ps modulo (p−1)m. -/
def H2 : Prop :=
  ∀ m : ℕ, 6 ≤ m → Even m → 2 ≤ m.primeFactors.card →
    let s := sigma 1 m
    Odd s → ∀ p ∈ (s - 5).primeFactors, 5 ≤ p →
      (∀ q ∈ m.primeFactors, q < p) →
      let U := s + 5 * (p - 1)
      let e := U.factorization p
      let r := (p * s - 1) % ((p - 1) * m) + 1
      2 ≤ e → Even e → r * p^e ≠ U

lemma sigma_lower {m : ℕ} (hm : m ≠ 0) : m ≤ sigma 1 m := by
  rw [sigma_one_apply]
  exact single_le_sum (f := fun d : ℕ => d) (fun i _ => Nat.zero_le i)
    (Nat.mem_divisors.mpr ⟨dvd_refl m, hm⟩)

/-- Multiplication by p−1 removes the geometric sum. -/
lemma balance {p m : ℕ} (hp : p.Prime) (hc : ¬ p ∣ m) (e Q : ℕ) :
    sigma 1 (m * p^e) = 5 + m * p^e * Q ↔
      p * sigma 1 m * p^e =
        (sigma 1 m + 5 * (p - 1)) + (p - 1) * m * Q * p^e := by
  have hcop : m.Coprime (p^e) := (hp.coprime_iff_not_dvd.mpr hc).symm.pow_right _
  have hp2 := hp.two_le
  have ht : sigma 1 (p^e) * (p - 1) + 1 = p^e * p := by
    rw [sigma_one_apply_prime_pow hp, ← pow_succ]
    simpa only [Nat.sub_add_cancel (show 1 ≤ p by omega)] using geom_sum_mul_add (p-1) (e+1)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hg := congrArg (sigma 1 m * ·) ht
  constructor
  · intro h
    nlinarith only [hg, congrArg (· * (p - 1)) h]
  · intro h
    apply Nat.eq_of_mul_eq_mul_right (show 0 < p-1 by omega)
    nlinarith only [hg, h]

/-- A positive difference in the cross-multiplied identity is smaller
than D. Hence it is the positive remainder, and Q is forced as well. -/
lemma quotient_data {a D U P Q : ℕ} (hD : 0 < D) (hU : 0 < U)
    (hsmall : U < D * P) (he : a * P = U + D * Q * P) :
    let r := (a - 1) % D + 1
    (a - 1) / D = Q ∧ a = r + D * Q ∧ r < D ∧ r * P = U := by
  intro r
  let t := a - D * Q
  have ht : t * P = U := by
    unfold t
    rw [Nat.sub_mul, he, Nat.add_sub_cancel]
  have ht0 : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega, zero_mul] at ht
    omega
  have htD : t < D := by
    by_contra! h
    have := Nat.mul_le_mul_right P h
    omega
  have ha : a = t + D * Q := by unfold t at *; omega
  have hdiv : (a - 1) / D = Q := by
    rw [show a - 1 = (t - 1) + D * Q by omega, Nat.add_mul_div_left _ _ hD,
      Nat.div_eq_of_lt (by omega : t-1 < D), zero_add]
  have hr : r = t := by
    have hh := Nat.mod_add_div (a - 1) D
    rw [hdiv] at hh
    unfold r
    omega
  rw [hr]
  exact ⟨hdiv, ha, htD, ht⟩

/-- The quotient lies strictly between zero and p. In particular, p
cannot divide the residual factor, even when it divides σ(m). -/
lemma unit_residue {m p s r Q : ℕ} (hp : p.Prime) (hc : ¬ p ∣ m)
    (hms : m ≤ s) (hs : s ≤ (p - 1) * m)
    (hr : r < (p - 1) * m) (hr0 : 0 < r)
    (he : p * s = r + (p - 1) * m * Q) :
    0 < Q ∧ Q < p ∧ ¬ p ∣ r := by
  have hp2 := hp.two_le
  have hQ : 0 < Q := by
    by_contra! h
    rw [show Q = 0 by omega, mul_zero, add_zero] at he
    have hle := Nat.mul_le_mul (Nat.sub_le p 1) hms
    omega
  have hlt : Q < p := by
    by_contra! h
    have hle := Nat.mul_le_mul hs h
    rw [mul_comm s p] at hle
    omega
  refine ⟨hQ, hlt, fun h => ?_⟩
  have hd : p ∣ r + (p - 1) * m * Q := he ▸ dvd_mul_right p s
  rcases hp.dvd_mul.mp ((Nat.dvd_add_iff_right h).mpr hd) with hmul | hq
  · rcases hp.dvd_mul.mp hmul with hd' | hm
    · have := Nat.le_of_dvd (by omega : 0 < p-1) hd'
      omega
    · exact hc hm
  · exact (not_le.mpr hlt) (Nat.le_of_dvd hQ hq)

/-- No guessing the exponent: the entire p-part of U is forced. -/
lemma reconstruct (bound : H1) {m p e : ℕ} (hm : 6 ≤ m) (hp : p.Prime)
    (hp5 : 5 ≤ p) (he : 1 ≤ e) (hsm : ∀ q ∈ m.primeFactors, q < p)
    (hmod : sigma 1 (m * p^e) % (m * p^e) = 5) :
    let s := sigma 1 m
    let D := (p - 1) * m
    let U := s + 5 * (p - 1)
    let r := (p * s - 1) % D + 1
    p ∈ (s - 5).primeFactors ∧ U.factorization p = e ∧
      (p * s - 1) / D = sigma 1 (m * p^e) / (m * p^e) ∧ r * p^e = U := by
  intro s D U r
  have hm0 : m ≠ 0 := by omega
  have hc : ¬ p ∣ m := fun h => (lt_irrefl p)
    (hsm p (Nat.mem_primeFactors.mpr ⟨hp, h, hm0⟩))
  let Q := sigma 1 (m * p^e) / (m * p^e)
  have hq : sigma 1 (m * p^e) = 5 + m * p^e * Q := by
    simpa only [Q, hmod] using (Nat.mod_add_div (sigma 1 (m * p^e)) (m * p^e)).symm
  have hms : m ≤ s := sigma_lower hm0
  have hs : s ≤ D := bound m p hm0 hp.two_le hsm
  have hu : 0 < U := by unfold U; omega
  have hd : 0 < D := by omega
  have hpP : p ≤ p^e := by simpa using Nat.pow_le_pow_right hp.pos he
  have hsmall : U < D * p^e := by
    have h1 : 5 * (p - 1) ≤ D := by
      unfold D
      rw [mul_comm 5]
      exact Nat.mul_le_mul_left _ (by omega)
    have h2 := Nat.mul_le_mul_left D (show 3 ≤ p^e by omega)
    unfold U
    omega
  obtain ⟨hdiv, ha, hr, hrU⟩ := quotient_data hd hu hsmall ((balance hp hc e Q).mp hq)
  obtain ⟨_, _, hnr⟩ := unit_residue hp hc hms hs hr (Nat.succ_pos _) ha
  have hU : U = r * p^e := hrU.symm
  have hpd : p ∣ U := hU.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by omega : e ≠ 0)) r
  have hps : p ∣ s - 5 := by
    rw [show U = (s - 5) + p * 5 by unfold U; omega] at hpd
    exact (Nat.dvd_add_iff_left (dvd_mul_right p 5)).mpr hpd
  refine ⟨Nat.mem_primeFactors.mpr ⟨hp, hps, by omega⟩, ?_, hdiv, hrU⟩
  rw [hU, Nat.factorization_mul (show r ≠ 0 by unfold r; omega) (pow_ne_zero _ hp.ne_zero),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnr,
    Nat.factorization_pow_self hp, zero_add]

/-- Conversely an equality in the finite test reconstructs an actual
remainder-five example. No divisor-sum bound is needed in this direction. -/
lemma recover {m p e : ℕ} (hm : 6 ≤ m) (hp : p.Prime)
    (hsm : ∀ q ∈ m.primeFactors, q < p)
    (heq : ((p * sigma 1 m - 1) % ((p - 1) * m) + 1) * p^e =
      sigma 1 m + 5 * (p - 1)) :
    sigma 1 (m * p^e) % (m * p^e) = 5 := by
  have hm0 : m ≠ 0 := by omega
  have hc : ¬ p ∣ m := fun h => (lt_irrefl p)
    (hsm p (Nat.mem_primeFactors.mpr ⟨hp, h, hm0⟩))
  let D := (p - 1) * m
  let Q := (p * sigma 1 m - 1) / D
  have ha : p * sigma 1 m = (p * sigma 1 m - 1) % D + 1 + D * Q := by
    have hh := Nat.mod_add_div (p * sigma 1 m - 1) D
    have hpos := Nat.mul_pos hp.pos (show 0 < sigma 1 m from lt_of_lt_of_le
      (by omega) (sigma_lower hm0))
    unfold Q
    omega
  have hh : sigma 1 (m * p^e) = 5 + m * p^e * Q := by
    apply (balance hp hc e Q).mpr
    rw [ha, add_mul, heq]
  have hlarge : 5 < m * p^e := by
    have := Nat.mul_le_mul_left m (show 1 ≤ p^e from Nat.pow_pos hp.pos)
    omega
  rw [hh, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlarge]

lemma necessary (step : OMA.R_OeisA76495_conjecture_R1.H2) : H2 := by
  intro m hm hme _ s _ p hps _ hsm U e r _ _ heq
  have hp := Nat.prime_of_mem_primeFactors hps
  have hmod := recover (e := e) hm hp hsm heq
  have hn : Even (m * p^e) := hme.mul_right _
  have hn0 : 0 < m * p^e := Nat.mul_pos (by omega) (Nat.pow_pos hp.pos)
  apply step _ hn (SigmaFive.three_le_primeFactors_card hn0 hmod) _ hmod
  have he := Nat.mod_add_div (sigma 1 (m * p^e)) (m * p^e)
  rw [hmod] at he
  rw [← he]
  exact (by decide : Odd (5 : ℕ)).add_even (hn.mul_right _)

lemma even_exp {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : Odd (sigma 1 (p^e))) :
    Even e := by
  have ho := hp.odd_of_ne_two (by omega)
  rw [sigma_one_apply_prime_pow hp, Finset.odd_sum_iff_odd_card_odd] at hs
  have hh : (Finset.range (e+1)).filter (fun i => Odd (p^i)) = Finset.range (e+1) :=
    Finset.filter_true_of_mem (fun _ _ => ho.pow)
  rw [hh, Finset.card_range, Nat.odd_iff] at hs
  rw [Nat.even_iff]
  omega

/-- Extract the largest prime with its full exponent and keep the support
and parity information on the complementary factor. -/
lemma split_largest {n : ℕ} (hn : Even n) (hk : 3 ≤ n.primeFactors.card)
    (hodd : Odd (sigma 1 n)) :
    ∃ m p e : ℕ, n = m * p^e ∧ 6 ≤ m ∧ Even m ∧ 2 ≤ m.primeFactors.card ∧
      Odd (sigma 1 m) ∧ p.Prime ∧ 5 ≤ p ∧ (∀ q ∈ m.primeFactors, q < p) ∧
      2 ≤ e ∧ Even e := by
  have hn0 : n ≠ 0 := by intro h; simp [h] at hk
  have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let p := n.primeFactors.max' hne
  have hpn : p ∈ n.primeFactors := Finset.max'_mem _ hne
  have hp := Nat.prime_of_mem_primeFactors hpn
  have hmax : ∀ q ∈ n.primeFactors, q ≤ p := fun _ h => Finset.le_max' _ _ h
  have hp5 : 5 ≤ p := by
    by_contra! h
    have hsub : n.primeFactors ⊆ {2,3} := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hq2 := hqp.two_le
      have hq4 : q ≠ 4 := by intro h4; rw [h4] at hqp; exact (by decide : ¬ Nat.Prime 4) hqp
      have := hmax q hq
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have := Finset.card_le_card hsub
    rw [show ({2,3} : Finset ℕ).card = 2 by decide] at this
    omega
  let e := n.factorization p
  let m := n / p^e
  have hm : 0 < m := Nat.ordCompl_pos p hn0
  have he : 1 ≤ e := (hp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpn)
  have hc : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hnm : n = m * p^e := by rw [mul_comm]; exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hsm : ∀ q ∈ m.primeFactors, q < p := by
    intro q hq
    have hqn := Nat.primeFactors_mono (Nat.ordCompl_dvd n p) hn0 hq
    apply lt_of_le_of_ne (hmax q hqn)
    intro heq
    exact hc (heq ▸ Nat.dvd_of_mem_primeFactors hq)
  have hmcard : 2 ≤ m.primeFactors.card := by
    rw [hnm, Nat.primeFactors_mul hm.ne' (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_prime_pow (by omega : e ≠ 0) hp] at hk
    have hh := Finset.card_union_le m.primeFactors {p}
    rw [Finset.card_singleton] at hh
    omega
  have hop : Odd (p^e) := (hp.odd_of_ne_two (by omega)).pow
  have hme : Even m := (Nat.even_mul.mp (hnm ▸ hn : Even (m*p^e))).resolve_right
    (Nat.not_even_iff_odd.mpr hop)
  have hm6 : 6 ≤ m := by
    by_contra! h
    have := Nat.even_iff.mp hme
    have hf : m.primeFactors = {2} := by
      rcases (show m = 2^1 ∨ m = 2^2 by norm_num; omega) with h | h
      · rw [h, Nat.primeFactors_prime_pow (by decide : (1 : ℕ) ≠ 0) Nat.prime_two]
      · rw [h, Nat.primeFactors_prime_pow (by decide : (2 : ℕ) ≠ 0) Nat.prime_two]
    rw [hf, Finset.card_singleton] at hmcard
    omega
  have hcop : m.Coprime (p^e) := (hp.coprime_iff_not_dvd.mpr hc).symm.pow_right _
  rw [hnm, isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.odd_mul] at hodd
  have hev := even_exp hp hp5 hodd.2
  have := Nat.even_iff.mp hev
  exact ⟨m, p, e, hnm, hm6, hme, hmcard, hodd.1, hp, hp5, hsm, by omega, hev⟩

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R1.H2 := by
  intro bound test n hn hk ho hmod
  obtain ⟨m, p, e, rfl, hm, hme, hmc, hs, hp, hp5, hsm, he, hev⟩ :=
    split_largest hn hk ho
  obtain ⟨hps, hu, _, hr⟩ := reconstruct bound hm hp hp5 (by omega : 1 ≤ e) hsm hmod
  have ht := test m hm hme hmc hs p hps hp5 hsm
  dsimp only at ht
  rw [hu] at ht
  exact ht he hev hr

end OMA.R_OeisA76495_conjecture_R1_H2_R2
