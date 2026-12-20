import OMAReductions.R_oeis_a373848_R1

/-!
# Inverse digit restrictions for distinct prime factors

Credit: @ihor-sokoliuk

Use weights P(s) equal to the product of the primes strictly below s.
The unknown in each remaining problem is the normalized sum m. In the
odd case the half-gap d must pass a square test. The two cases use
different congruences at the least prime of m.

We invoke first_digit, tail_factor_parity and digit_exponent_lt from
https://github.com/lefttosolve2/open-math-agents/blob/f159a93fb5adab3c0cf3f35173423fe7d162898f/reductions/oeis-a373848.R1.lean
-/

namespace OMA.R_oeis_a373848_R1_H1_R2

open OMA.S_oeis_a373848 OMA.R_oeis_a373848_R1 ArithmeticFunction

/-- With one even prime, m is a shifted fixed point for the weighted sum.
It has at least two distinct prime factors, all at least five. -/
def H1 : Prop :=
  let P (s : ℕ) := ∏ i ∈ Finset.range s.primeCounting', Nat.nth Nat.Prime i
  ∀ m : ℕ, 1 < m → 5 ≤ m.minFac → m.minFac ^ 2 ≤ m →
    Even (cardFactors m) → (∀ s : ℕ, s.Prime → m.factorization s < s) →
    (∀ s t : ℕ, s.Prime → 0 < t → m ≠ s ^ t) →
    m.factorization.sum (fun s e => e * P s) = 6 * (m - 1) →
    m.minFac ∣ 6 + P m.minFac * m.factorization m.minFac →
    ¬ (3 * m - 2).Prime

/-- For two odd primes the discriminant must be a square. Its root d is the
half-gap. Both prime candidates exceed the least prime of m. -/
def H2 : Prop :=
  let P (s : ℕ) := ∏ i ∈ Finset.range s.primeCounting', Nat.nth Nat.Prime i
  ∀ m d : ℕ, 1 < m → 3 ≤ m.minFac → m.minFac ^ 2 ≤ m →
    Even (cardFactors m) → (∀ s : ℕ, s.Prime → m.factorization s < s) →
    0 < d → d + m.minFac < m →
    m ^ 2 = 1 + m.factorization.sum (fun s e => e * P s) + d ^ 2 →
    m.minFac ∣ 1 + P m.minFac * m.factorization m.minFac + d ^ 2 →
    ¬ ((m - d).Prime ∧ (m + d).Prime)

/-- Inverting the digit product, with an arbitrary initial index. -/
def H3 : Prop :=
  ∀ n k : ℕ, 0 < go n k ∧
    (go n k).factorization.sum (fun r e => e * ∏ i ∈ Finset.range (Nat.primeCounting' r), Nat.nth Nat.Prime i) =
      n * ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

/-- Ordering primes agrees with ordering their positions in the radix list. -/
lemma prime_position {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (h : s < t) :
    s.primeCounting' < t.primeCounting' := by
  apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
  unfold Nat.primeCounting'
  rwa [Nat.nth_count hs, Nat.nth_count ht]

lemma weight_multiple {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (h : s < t) :
    let P (s : ℕ) := ∏ i ∈ Finset.range s.primeCounting', Nat.nth Nat.Prime i
    P s * s ∣ P t := by
  let f := Nat.nth Nat.Prime
  have incl := Finset.range_mono (Nat.succ_le_of_lt (prime_position hs ht h))
  have hh := Finset.prod_dvd_prod_of_subset _ _ f incl
  rw [Finset.prod_range_succ, show f s.primeCounting' = s from Nat.nth_count hs] at hh
  exact hh

/-- The first occupied digit determines the code modulo the next place value. -/
lemma first_occupied {m : ℕ} (hm : 1 < m) :
    let P (s : ℕ) := ∏ i ∈ Finset.range s.primeCounting', Nat.nth Nat.Prime i
    ∃ t : ℕ, m.factorization.sum (fun s e => e * P s) =
      P m.minFac * (m.factorization m.minFac + m.minFac * t) := by
  let P (s : ℕ) := ∏ i ∈ Finset.range s.primeCounting', Nat.nth Nat.Prime i
  have hr := Nat.minFac_prime hm.ne'
  have hmem : m.minFac ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, Nat.minFac_dvd m, by omega⟩
  have div : P m.minFac * m.minFac ∣
      ∑ s ∈ m.primeFactors.erase m.minFac, m.factorization s * P s := by
    apply Finset.dvd_sum
    intro s hs
    obtain ⟨ne, hi⟩ := Finset.mem_erase.mp hs
    obtain ⟨hs, dvd, _⟩ := Nat.mem_primeFactors.mp hi
    have hlt := lt_of_le_of_ne (Nat.minFac_le_of_dvd hs.two_le dvd) ne.symm
    exact dvd_mul_of_dvd_right (weight_multiple hr hs hlt) _
  obtain ⟨t, ht⟩ := div
  refine ⟨t, ?_⟩
  change ∑ s ∈ m.primeFactors, m.factorization s * P s = _
  rw [← Finset.add_sum_erase _ _ hmem, ht]
  dsimp only [P]
  ring

lemma weight_odd {s : ℕ} (hs : 5 ≤ s) :
    ∃ b : ℕ, Odd b ∧ (∏ i ∈ Finset.range s.primeCounting', Nat.nth Nat.Prime i) = 6 * b := by
  have hpos : 2 ≤ s.primeCounting' := by
    have h := Nat.count_monotone Nat.Prime hs
    change (5 : ℕ).primeCounting' ≤ s.primeCounting' at h
    rwa [← Nat.nth_prime_two_eq_five, Nat.primeCounting'_nth_eq] at h
  generalize s.primeCounting' = k at *
  induction k, hpos using Nat.le_induction with
  | base =>
    refine ⟨1, by decide, ?_⟩
    simp [Finset.prod_range_succ, Nat.nth_prime_one_eq_three, Nat.nth_prime_zero_eq_two]
  | succ k hk ih =>
    obtain ⟨b, hb, he⟩ := ih
    have odd := (Nat.prime_nth_prime k).odd_of_ne_two (by have := Nat.add_two_le_nth_prime k; omega)
    exact ⟨_, hb.mul odd, by rw [Finset.prod_range_succ, he, mul_assoc]⟩

/-- An odd base raised to a multiple of 2^k is 1 modulo 2^(k+1). -/
lemma pow_two_extra {a : ℕ} (ha : Odd a) (k : ℕ) :
    ∃ b : ℕ, a ^ (2 ^ k) = 1 + 2 ^ (k + 1) * b := by
  induction k with
  | zero =>
    obtain ⟨b, hb⟩ := ha
    exact ⟨b, by simp [hb, add_comm]⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b + 2 ^ k * b ^ 2, ?_⟩
    rw [pow_succ 2 k, pow_mul, hb]
    ring

lemma no_odd_slope {a t b : ℕ} (ha : Odd a) (ht : 0 < t) (hb : Odd b) :
    a ^ t ≠ 1 + t * b := by
  obtain ⟨k, u, hodd, hu⟩ := Nat.exists_eq_two_pow_mul_odd ht.ne'
  intro he
  rw [hu, mul_comm (2 ^ k) u, pow_mul] at he
  obtain ⟨c, hc⟩ := pow_two_extra (ha.pow (n := u)) k
  have h : 2 ^ k * (u * b) = 2 ^ k * (2 * c) := by
    rw [← mul_assoc, mul_comm (2 ^ k) u, ← mul_assoc, ← pow_succ]
    omega
  have ee := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k) h
  have := Nat.odd_iff.mp (hodd.mul hb)
  omega

/-- The normalized fixed point cannot be a prime power. -/
lemma shifted_not_power {m : ℕ} (h5 : 5 ≤ m.minFac)
    (code : m.factorization.sum (fun r e => e * ∏ i ∈ Finset.range (Nat.primeCounting' r), Nat.nth Nat.Prime i) = 6 * (m - 1))
    (hm : 1 < m) (s t : ℕ) (hs : s.Prime) (ht : 0 < t) : m ≠ s ^ t := by
  intro he
  have hsm : s ∣ m := he ▸ dvd_pow_self s ht.ne'
  have hs5 := h5.trans (Nat.minFac_le_of_dvd hs.two_le hsm)
  obtain ⟨b, hb, heq⟩ := weight_odd hs5
  have hc := code
  rw [he, hs.factorization_pow, Finsupp.sum_single_index (by simp), heq] at hc
  apply no_odd_slope (hs.odd_of_ne_two (by omega)) ht hb
  rw [← he] at hc ⊢
  rw [show t * (6 * b) = 6 * (t * b) by ring] at hc
  omega

lemma sum_coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hl : p < q) :
    Nat.Coprime (p * q) (p + q) := by
  have h := (Nat.coprime_primes hp hq).mpr hl.ne
  exact Nat.Coprime.mul_left (by rw [add_comm]; exact Nat.coprime_add_self_right.mpr h)
    (Nat.coprime_add_self_right.mpr h.symm)

lemma omega_square {m : ℕ} (hm : 1 < m) (he : Even (cardFactors m)) : m.minFac ^ 2 ≤ m := by
  apply Nat.minFac_sq_le_self (by omega)
  intro hp
  rw [cardFactors_apply_prime hp] at he
  exact (by decide : ¬ Even (1 : ℕ)) he

/-- Saturating the preceding base-3 digit would exceed its universal digit bound
if any factor of 3 remained in a tail starting at base 5. -/
lemma no_three_tail (n : ℕ) (pos : 0 < go n 2) : ¬ 3 ∣ go n 2 := by
  have hs : go (3 * n + 2) 1 = 3 ^ 2 * go n 2 := by
    rw [go, Nat.nth_prime_one_eq_three]
    rw [show (3 * n + 1 + 1) % 3 = 2 by omega,
      show (3 * n + 1 + 1) / 3 = n by omega]
  intro h
  have bound := digit_exponent_lt Nat.prime_three (3 * n + 2) 1
  rw [hs] at bound
  have div : 3 ^ 3 ∣ 3 ^ 2 * go n 2 := Nat.mul_dvd_mul_left _ h
  exact (Nat.not_le_of_gt bound)
    ((Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mp div)

lemma with_two (h1 : H1) (inv : H3) {q : ℕ} (hq : q.Prime) (h3 : 3 < q)
    (h : pbe (2 * q) = 2 + q) : False := by
  have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hmod : q % 3 ≠ 0 := by
    intro hz
    exact h3.ne' ((hq.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_of_mod_eq_zero hz))
  rw [first_digit, show (2 * q) % 2 = 0 by omega,
    show (2 * q) / 2 = q by omega, pow_zero, one_mul] at h
  have hg : go q 1 = 3 ^ (q % 3) * go (q / 3) 2 := by
    cases q with
    | zero => omega
    | succ q => rw [go, Nat.nth_prime_one_eq_three]
  rw [hg] at h
  have hdiv : 3 ∣ 2 + q := h ▸ dvd_mul_of_dvd_left (dvd_pow_self 3 hmod) _
  rw [show q % 3 = 1 by omega, pow_one] at h
  let m := go (q / 3) 2
  change 3 * m = 2 + q at h
  have hm : 1 < m := by omega
  have h5 : 5 ≤ m.minFac := by
    have hr := Nat.minFac_prime hm.ne'
    have hd := Nat.minFac_dvd m
    have hn : ¬ 3 ∣ m := no_three_tail (q / 3) (by change 0 < m; omega)
    have h2 : ¬ 2 ∣ m := by omega
    by_contra! lt
    have hsmall : m.minFac = 2 ∨ m.minFac = 3 := by
      generalize m.minFac = r at hr lt ⊢
      interval_cases r <;> norm_num at *
    rcases hsmall with he | he
    · exact h2 (he ▸ hd)
    exact hn (he ▸ hd)
  have he : Even (cardFactors m) := by
    rw [Nat.even_iff]
    change cardFactors (go (q / 3) 2) % 2 = 0
    rw [tail_factor_parity _ _ (by decide)]
    omega
  have hc : m.factorization.sum (fun r e => e * ∏ i ∈ Finset.range (Nat.primeCounting' r), Nat.nth Nat.Prime i) = 6 * (m - 1) := by
    have hx := (inv (q / 3) 2).2
    rw [show (∏ i ∈ Finset.range 2, Nat.nth Nat.Prime i) = 6 by
      simp [Finset.prod_range_succ, Nat.nth_prime_one_eq_three, Nat.nth_prime_zero_eq_two]] at hx
    exact hx.trans (by omega)
  apply h1 m hm h5 (omega_square hm he) he (fun _ hs => digit_exponent_lt hs _ _)
    (shifted_not_power h5 hc hm) hc _ (by rwa [show 3 * m - 2 = q by omega])
  obtain ⟨t, ht⟩ := first_occupied hm
  rw [ht] at hc
  have hd := dvd_mul_of_dvd_right (Nat.minFac_dvd m) 6
  let P := ∏ i ∈ Finset.range m.minFac.primeCounting', Nat.nth Nat.Prime i
  change m.minFac ∣ 6 + P * m.factorization m.minFac
  apply (Nat.dvd_add_iff_left (dvd_mul_right m.minFac (P * t))).mpr
  rw [show 6 + P * m.factorization m.minFac + m.minFac * (P * t) =
      6 + P * (m.factorization m.minFac + m.minFac * t) by ring]
  change P * (m.factorization m.minFac + m.minFac * t) = _ at hc
  rw [hc, show 6 + 6 * (m - 1) = 6 * m by omega]
  exact hd

lemma both_odd (h2 : H2) (inv : H3) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : 2 < p) (hl : p < q) (h : pbe (p * q) = p + q) : False := by
  have op := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have oq := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have odd : p * q % 2 = 1 := by rw [Nat.mul_mod, op, oq]
  have bound := digit_exponent_lt Nat.prime_two (p * q) 0
  change (pbe (p * q)).factorization 2 < 2 at bound
  rw [h] at bound
  rw [first_digit, odd, pow_one] at h
  let m := go (p * q / 2) 1
  change 2 * m = p + q at h
  have hm : 1 < m := by omega
  have hodd : ¬ 2 ∣ m := by
    intro ha
    have hh : 2 ^ 2 ∣ p + q := by rw [← h]; exact Nat.mul_dvd_mul_left _ ha
    exact (Nat.not_le_of_gt bound)
      ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hh)
  have hr := Nat.minFac_prime hm.ne'
  have h3 : 3 ≤ m.minFac := by
    have hn : m.minFac ≠ 2 := fun he => hodd (he ▸ Nat.minFac_dvd m)
    have := hr.two_le
    omega
  let d := m - p
  have hd : 0 < d := by dsimp [d]; omega
  have hp' : m - d = p := by dsimp [d]; omega
  have hq' : m + d = q := by dsimp [d]; omega
  have he : Even (cardFactors m) := by
    have h4 : p * q % 4 = 1 := by
      have hor : (p % 4 = 1 ∧ q % 4 = 1) ∨ (p % 4 = 3 ∧ q % 4 = 3) := by omega
      rw [Nat.mul_mod]
      rcases hor with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    rw [Nat.even_iff]
    change cardFactors (go (p * q / 2) 1) % 2 = 0
    rw [tail_factor_parity _ _ (by decide)]
    omega
  let P (s : ℕ) := ∏ i ∈ Finset.range s.primeCounting', Nat.nth Nat.Prime i
  have hc : p * q = 1 + m.factorization.sum (fun s e => e * P s) := by
    have hx := (inv (p * q / 2) 1).2
    rw [show (∏ i ∈ Finset.range 1, Nat.nth Nat.Prime i) = 2 by
      simp [Nat.nth_prime_zero_eq_two]] at hx
    change m.factorization.sum (fun s e => e * P s) = _ at hx
    rw [hx]
    omega
  obtain ⟨t, ht⟩ := first_occupied hm
  have hrp : m.minFac < p := by
    rcases lt_trichotomy m.minFac p with hlt | heq | hgt
    · exact hlt
    · have hem : p ∣ m := heq ▸ Nat.minFac_dvd m
      have hdv : p ∣ p + q := by rw [← h]; exact dvd_mul_of_dvd_right hem _
      have cop := (Nat.coprime_mul_iff_left.mp (sum_coprime hp hq hl)).1
      exact (hp.coprime_iff_not_dvd.mp cop hdv).elim
    have dw : p ∣ P m.minFac := (dvd_mul_left p (P p)).trans (weight_multiple hp hr hgt)
    have hm' : p ∣ m.factorization.sum (fun s e => e * P s) := by
      rw [ht]
      exact dvd_mul_of_dvd_left dw _
    have one : p ∣ 1 := (Nat.dvd_add_iff_left hm').mpr (hc ▸ dvd_mul_right p q)
    exact (hp.not_dvd_one one).elim
  have sq : m ^ 2 = 1 + m.factorization.sum (fun s e => e * P s) + d ^ 2 := by
    rw [← hc]
    have hmd : m = p + d := by dsimp [d]; omega
    rw [← hq', hmd]
    ring
  apply h2 m d hm h3 (omega_square hm he) he (fun _ hs => digit_exponent_lt hs _ _)
    hd (by omega) sq _ (by rw [hp', hq']; exact ⟨hp, hq⟩)
  change m.minFac ∣ 1 + P m.minFac * m.factorization m.minFac + d ^ 2
  apply (Nat.dvd_add_iff_left (dvd_mul_right m.minFac (P m.minFac * t))).mpr
  rw [ht] at sq
  change m ^ 2 = 1 + P m.minFac * (m.factorization m.minFac + m.minFac * t) + d ^ 2 at sq
  rw [show 1 + P m.minFac * m.factorization m.minFac + d ^ 2 +
      m.minFac * (P m.minFac * t) = m ^ 2 by rw [sq]; ring]
  exact dvd_pow (Nat.minFac_dvd m) (by decide)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a373848_R1.H1 := by
  intro h1 h2 inv p q hp hq hl h
  rcases hp.eq_two_or_odd with rfl | ho
  · by_cases h3 : q = 3
    · rw [h3]
    have := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
    exact (with_two h1 inv hq (by omega) h).elim
  have := hp.two_le
  exact (both_odd h2 inv hp hq (by omega) hl h).elim

end OMA.R_oeis_a373848_R1_H1_R2

