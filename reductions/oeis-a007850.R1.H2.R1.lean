import OMAReductions.R_oeis_a007850_R1

-- Reduction oeis-a007850.R1.H2.R1 of Giuga numbers and the arithmetic derivative
-- Credit: @ihor-sokoliuk

/-!
The multiplier characterization and the idea of a scaled excess over a reciprocal
cutoff come from the parent reduction.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a007850.R1.lean

For odd n with arithmetic derivative a*n+1, reciprocity forces the prime count to
equal a+1 modulo eight. We track the exact exponent of the Jacobi sign by expanding
the product of the odd factors, and then use the defining Giuga congruences.
At a=2 a deficit in the reciprocal sum forces small primes, while the remaining
prime set determines its largest missing factor. For larger even a a sieve followed by
five density estimates per doubling gives an exponential lower bound for the count.
-/

namespace OMA.R_oeis_a007850_R1_H2_R1

open Finset OMA.S_oeis_a007850 OMA.GiugaDeriv

/-- Multiplicativity in a product of odd denominators. -/
theorem odd_prod_jacobi (S : Finset ℕ) (ho : ∀ p ∈ S, Odd p) (z : ℤ) :
    Odd (∏ p ∈ S, p) ∧ (∏ p ∈ S, jacobiSym z p) = jacobiSym z (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    obtain ⟨hodd, hj⟩ := ih fun q hq => ho q (mem_insert_of_mem hq)
    have op := ho p (mem_insert_self ..)
    rw [prod_insert hp, prod_insert hp, hj, jacobiSym.mul_right' _
      (by rintro he; rw [he] at op; simp at op) (by rintro he; rw [he] at hodd; simp at hodd)]
    exact ⟨op.mul hodd, rfl⟩

/-- Adding one prime contributes the same cross-term to the product expansion and to
the exponent of the quadratic reciprocity sign. -/
theorem jacobi_expansion (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (ho : ∀ p ∈ S, Odd p) :
    ∃ e : ℕ, (∏ p ∈ S, p) + S.card = 1 + (∑ p ∈ S, p) + 4 * e ∧
      (∏ p ∈ S, jacobiSym (((∏ q ∈ S, q) / p : ℕ) : ℤ) p) = (-1 : ℤ)^e := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p S hps ih =>
    have pp := hp p (mem_insert_self ..)
    have op := ho p (mem_insert_self ..)
    have hp' : ∀ q ∈ S, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    have ho' : ∀ q ∈ S, Odd q := fun q hq => ho q (mem_insert_of_mem hq)
    obtain ⟨e, heu, hej⟩ := ih hp' ho'
    let m := ∏ q ∈ S, q
    obtain ⟨om, hj⟩ := odd_prod_jacobi S ho' p
    have hcop : Nat.Coprime p m := by
      apply Nat.coprime_prod_right_iff.mpr
      exact fun q hq => (Nat.coprime_primes pp (hp' q hq)).mpr
        (fun he => hps (he.symm ▸ hq))
    have hsq : jacobiSym p m ^ 2 = 1 := by
      apply jacobiSym.sq_one
      simpa [Int.gcd] using hcop.gcd_eq_one
    refine ⟨m / 2 * (p / 2) + e, ?_, ?_⟩
    · rw [prod_insert hps, card_insert_of_notMem hps, sum_insert hps]
      have hm : m = 2 * (m / 2) + 1 := by rw [Nat.odd_iff] at om; change m % 2 = 1 at om; omega
      have hpp : p = 2 * (p / 2) + 1 := by rw [Nat.odd_iff] at op; omega
      have hprod : p * m + 1 = p + m + 4 * (m / 2 * (p / 2)) := by
        nth_rw 1 [hm]
        nth_rw 1 [hpp]
        nlinarith
      change p * m + _ = _
      change m + _ = _ at heu
      omega
    · rw [prod_insert hps, prod_insert hps, Nat.mul_div_cancel_left _ pp.pos]
      have hex : (∏ q ∈ S, jacobiSym ((p * m / q : ℕ) : ℤ) q) =
          (∏ q ∈ S, jacobiSym p q) * ∏ q ∈ S, jacobiSym ((m / q : ℕ) : ℤ) q := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun q hq => ?_
        have hd : q ∣ m := dvd_prod_of_mem (fun q : ℕ => q) hq
        rw [Nat.mul_div_assoc _ hd, Nat.cast_mul, jacobiSym.mul_left]
      change jacobiSym m p * (∏ q ∈ S, jacobiSym ((p * m / q : ℕ) : ℤ) q) = _
      rw [hex, hj, hej, jacobiSym.quadratic_reciprocity om op, pow_add]
      change (-1 : ℤ) ^ (m / 2 * (p / 2)) * jacobiSym p m *
        (jacobiSym p m * (-1 : ℤ) ^ e) = _
      linear_combination (-1 : ℤ) ^ (m / 2 * (p / 2)) * (-1 : ℤ) ^ e * hsq

theorem odd_factor {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) : Odd p :=
  (Nat.odd_mul.mp (show Odd ((n / p) * p) by
    rwa [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)])).2

/-- For Giuga numbers all the symbols are one, so the total exponent is even. -/
theorem prime_sum_mod_eight {n : ℕ} (h : IsGiuga n) (ho : Odd n) :
    n + n.primeFactors.card ≡ 1 + (∑ p ∈ n.primeFactors, p) [MOD 8] := by
  obtain ⟨e, heu, hej⟩ := jacobi_expansion n.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) (fun _ hp => odd_factor ho hp)
  rw [Nat.prod_primeFactors_of_squarefree (giuga_squarefree h)] at heu hej
  have hj : ∀ p ∈ n.primeFactors, jacobiSym ((n / p : ℕ) : ℤ) p = 1 := by
    intro p hp
    have pos := Nat.div_pos (Nat.le_of_mem_primeFactors hp) (Nat.pos_of_mem_primeFactors hp)
    have he : 1 ≡ n / p [MOD p] := (Nat.modEq_iff_dvd' pos).mpr (h.2.2 p hp)
    have hi := Int.natCast_modEq_iff.mpr he
    rw [← jacobiSym.mod_left' hi, Nat.cast_one, jacobiSym.one_left]
  rw [prod_eq_one hj] at hej
  rcases Nat.even_or_odd e with ev | od
  · rw [Nat.even_iff] at ev
    unfold Nat.ModEq
    omega
  · rw [od.neg_one_pow] at hej
    norm_num at hej

theorem odd_square_mod_eight {x : ℕ} (ho : Odd x) : (x : ZMod 8) ^ 2 = 1 := by
  have hm : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by
    rw [Nat.odd_iff] at ho
    omega
  rw [← ZMod.natCast_mod x 8]
  rcases hm with h | h | h | h <;> rw [h] <;> decide

theorem giuga_mod_eight {n a : ℕ} (h : IsGiuga n) (ho : Odd n)
    (ha : arithDeriv n = a * n + 1) : n.primeFactors.card ≡ a + 1 [MOD 8] := by
  have hs := (ZMod.natCast_eq_natCast_iff ..).mpr (prime_sum_mod_eight h ho)
  push_cast at hs
  have ht : (n : ZMod 8) * arithDeriv n = ∑ p ∈ n.primeFactors, (p : ZMod 8) := by
    rw [arithDeriv, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [Nat.factorization_eq_one_of_squarefree (giuga_squarefree h)
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), one_mul]
    have hn := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
    have hod : Odd (n / p) := (Nat.odd_mul.mp (show Odd ((n / p) * p) by rwa [hn])).1
    have hn' : (n : ZMod 8) = ↑(n / p) * (p : ZMod 8) := by
      rw [← Nat.cast_mul, hn]
    rw [hn', mul_right_comm, ← sq, odd_square_mod_eight hod, one_mul]
  rw [ha, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at ht
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_add, Nat.cast_one]
  linear_combination hs - ht + (a : ZMod 8) * odd_square_mod_eight ho

/- A scaled upper sum for the excess over 1/11550. Small primes are tested directly.
Beyond 107 we use a coprimality sieve against 107 factorial. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_certificate :
    (∑ p ∈ (range 11550).filter (fun p => 3 ≤ p ∧
      (if p ≤ 107 then p.Prime else p.Coprime (Nat.factorial 107))),
      (115500000 / p + 1 - 10000)) ≤ 216885900 := by decide +kernel

theorem small_excess {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime ∧ Odd p) :
    (∑ p ∈ S, (1 / (p : ℚ))) ≤ 9389 / 5000 + S.card / (11550 : ℚ) := by
  let w : ℕ → ℕ := fun p => if p < 11550 then 115500000 / p + 1 - 10000 else 0
  have hmass : ∑ p ∈ S, w p ≤ 216885900 := by
    apply le_trans _ base_certificate
    dsimp only [w]
    rw [← sum_filter]
    apply sum_le_sum_of_subset
    intro p hp
    obtain ⟨hs, ht⟩ := mem_filter.mp hp
    obtain ⟨pr, od⟩ := h p hs
    have hl := pr.two_le
    rw [Nat.odd_iff] at od
    refine mem_filter.mpr ⟨mem_range.mpr ht, by omega, ?_⟩
    split
    · exact pr
    · exact pr.coprime_factorial_of_lt (by omega)
  have hsum : (∑ p ∈ S, (1 / (p : ℚ))) * 115500000 ≤
      ((S.card * 10000 + ∑ p ∈ S, w p : ℕ) : ℚ) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ p ∈ S, ((10000 + w p : ℕ) : ℚ) := by
        apply sum_le_sum
        intro p hp
        have pos := (h p hp).1.pos
        have ht : 115500000 ≤ (10000 + w p) * p := by
          by_cases hlt : p < 11550
          · have hu := Nat.mod_lt 115500000 pos
            have hv := Nat.div_add_mod 115500000 p
            have hb : 115500000 ≤ (115500000 / p + 1) * p := by
              rw [add_mul, one_mul, Nat.mul_comm _ p]
              omega
            apply hb.trans
            apply Nat.mul_le_mul_right
            simp only [w, if_pos hlt]
            omega
          · exact (show 115500000 ≤ 10000 * p by omega).trans
              (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
        rw [one_div_mul_eq_div]
        apply (div_le_iff₀ (by exact_mod_cast pos : 0 < (p : ℚ))).mpr
        exact_mod_cast ht
      _ = _ := by rw [← Nat.cast_sum, sum_add_distrib]; simp
  have hmass' := (Nat.cast_le (α := ℚ)).mpr hmass
  push_cast at hsum hmass'
  linarith

/-- A complete period modulo 2310 has 480 reduced residues. -/
theorem residue_count (t : ℕ) :
    ((Ico 0 (2310*t)).filter (fun p => Nat.Coprime 2310 p)).card ≤ 480 * t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he : Nat.totient 2310 = 480 := by decide +kernel
    rw [Nat.mul_succ, ← Ico_union_Ico_eq_Ico (Nat.zero_le (2310*t)) (Nat.le_add_right _ 2310),
      filter_union]
    refine (card_union_le _ _).trans ?_
    rw [Nat.filter_coprime_Ico_eq_totient, he]
    omega

/-- Adding the four exceptional odd primes keeps the density below 5/24. -/
theorem odd_prime_card {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime ∧ Odd p) {t : ℕ} (ht : 4 ≤ t)
    (hu : ∀ p ∈ S, p < 2310*t) : 24*S.card ≤ 5*(2310*t) := by
  have sub : S ⊆ ((Ico 0 (2310*t)).filter (fun p => Nat.Coprime 2310 p)) ∪
      {3, 5, 7, 11} := by
    intro p hp
    obtain ⟨pr, ho⟩ := h p hp
    by_cases hsmall : p ≤ 11
    · apply mem_union_right
      interval_cases p <;> first | decide | exfalso; revert pr ho; decide
    · apply mem_union_left
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _, hu p hp⟩, ?_⟩
      exact (pr.coprime_factorial_of_lt (show 11 < p by omega)).symm.of_dvd_left
        (by decide : 2310 ∣ Nat.factorial 11)
  have hl := (card_le_card sub).trans (card_union_le _ _)
  have he : ({3, 5, 7, 11} : Finset ℕ).card = 4 := by decide
  have hr := residue_count t
  omega

/-- Advance the reciprocal estimate by one block. Only primes below the new cutoff
contribute to the difference between successive linear upper bounds. -/
theorem advance {t r : ℕ} (ht : 0 < t) (hr : 4 ≤ r) {C : ℚ}
    (hb : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ Odd p) →
      (∑ p ∈ S, (1 / (p : ℚ))) ≤ C + S.card / (2310 * (r : ℚ) * t)) :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ Odd p) →
      (∑ p ∈ S, (1 / (p : ℚ))) ≤
        (C + 5 / (24 * (r : ℚ))) + S.card / (2310 * ((r+1 : ℕ) : ℚ) * t) := by
  intro S h
  let A := S.filter fun p => p < 2310*((r+1)*t)
  let B := S.filter fun p => ¬ p < 2310*((r+1)*t)
  have hA : ∀ p ∈ A, p.Prime ∧ Odd p := fun p hp => h p (mem_filter.mp hp).1
  have hcard := odd_prime_card hA (t := (r+1)*t)
    (by exact (show 4 ≤ r+1 by omega).trans (Nat.le_mul_of_pos_right _ ht))
    (fun _ hp => (mem_filter.mp hp).2)
  have hca : (24 : ℚ) * A.card ≤ 5 * (2310 * ((r+1 : ℕ) : ℚ) * t) := by
    rw [mul_assoc (2310 : ℚ)]
    exact_mod_cast hcard
  have hr' : 0 < r := by omega
  have hbA : (A.card : ℚ) / (2310 * (r : ℚ) * t) ≤
      5 / (24 * (r : ℚ)) + (A.card : ℚ) / (2310 * ((r+1 : ℕ) : ℚ) * t) := by
    push_cast at hca ⊢
    field_simp
    linarith
  have hbB : (∑ p ∈ B, (1 / (p : ℚ))) ≤ (B.card : ℚ) / (2310 * ((r+1 : ℕ) : ℚ) * t) := by
    calc
      _ ≤ ∑ _p ∈ B, (1 : ℚ) / (2310 * ((r+1 : ℕ) : ℚ) * t) := by
        apply sum_le_sum
        intro p hp
        apply one_div_le_one_div_of_le (by positivity)
        rw [mul_assoc (2310 : ℚ)]
        exact_mod_cast (le_of_not_gt (mem_filter.mp hp).2 : 2310*((r+1)*t) ≤ p)
      _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  have hcs : A.card + B.card = S.card := card_filter_add_card_filter_not _
  have hss : (∑ p ∈ A, (1 / (p : ℚ))) + (∑ p ∈ B, (1 / (p : ℚ))) =
      ∑ p ∈ S, (1 / (p : ℚ)) := sum_filter_add_sum_filter_not _ _ _
  rw [← hss, ← hcs, Nat.cast_add, add_div]
  linarith [hb A hA]

/-- Splitting the reciprocal increment into five blocks bounds each doubling
by 39/250, uniformly in the scale. -/
theorem dyadic_reciprocals (j : ℕ) :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ Odd p) →
      (∑ p ∈ S, (1 / (p : ℚ))) ≤
        (9389 / 5000 + 39 / 250 * j) + S.card / (11550 * (↑(2^j : ℕ) : ℚ)) := by
  induction j with
  | zero =>
    intro S h
    simpa using small_excess h
  | succ j ih =>
    have ht : 0 < (2^j : ℕ) := by positivity
    have h0 : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ Odd p) →
        (∑ p ∈ S, (1 / (p : ℚ))) ≤
          (9389 / 5000 + 39 / 250 * j) + S.card / (2310 * (↑(5 : ℕ) : ℚ) * (↑(2^j : ℕ) : ℚ)) := by
      norm_num
      simpa using ih
    have h1 := advance ht (by decide : 4 ≤ 5) h0
    have h2 := advance ht (by decide : 4 ≤ 5+1) h1
    have h3 := advance ht (by decide : 4 ≤ 5+1+1) h2
    have h4 := advance ht (by decide : 4 ≤ 5+1+1+1) h3
    have h5 := advance ht (by decide : 4 ≤ 5+1+1+1+1) h4
    intro S h
    specialize h5 S h
    push_cast at h5 ⊢
    rw [pow_succ, ← mul_assoc, mul_right_comm (11550 : ℚ)]
    norm_num at h5 ⊢
    linarith

theorem multiplier_ratio {n a : ℕ} (h : IsGiuga n) (he : arithDeriv n = a*n+1) :
    (∑ p ∈ n.primeFactors, (1 / (p : ℚ))) = a + 1 / (n : ℚ) := by
  have hn : 0 < (n : ℚ) := by exact_mod_cast Nat.zero_lt_of_lt h.1
  apply mul_right_cancel₀ hn.ne'
  rw [← derivative_ratio (giuga_squarefree h), he, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, add_mul, div_mul_cancel₀ _ hn.ne']

/-- Increasing the multiplier by one permits another six doublings of the cutoff. -/
theorem exponential_count {n a : ℕ} (h : IsGiuga n) (ho : Odd n)
    (ha : arithDeriv n = a*n+1) (ha4 : 4 ≤ a) :
    11800000 * 64^(a-4) < n.primeFactors.card := by
  let d := a - 4
  have had : (a : ℚ) = 4 + d := by exact_mod_cast (show a = 4 + d by dsimp [d]; omega)
  have hn : 0 < (n : ℚ) := by exact_mod_cast Nat.zero_lt_of_lt h.1
  have hb := dyadic_reciprocals (12+6*d) n.primeFactors fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, odd_factor ho hp⟩
  rw [multiplier_ratio h ha, had] at hb
  push_cast at hb
  rw [pow_add, pow_mul, show (2 : ℚ)^6 = 64 by norm_num] at hb
  have hd : (0 : ℚ) ≤ d := by positivity
  have hh : (1:ℚ)/4 < n.primeFactors.card / (11550 * (2^12 * (64 : ℚ)^d)) := by
    linarith [show (0:ℚ) < 1 / (n : ℚ) by positivity]
  have hc := (lt_div_iff₀ (by positivity)).mp hh
  have he : (11800000:ℚ) * 64^d < (n.primeFactors.card : ℚ) := by
    linarith [show (0:ℚ) < 64^d by positivity]
  exact_mod_cast he

/-- At multiplier two, omitting any sufficiently small odd prime breaks the budget. -/
theorem forced_factor {n p : ℕ} (h : IsGiuga n) (ho : Odd n) (he : arithDeriv n = 2*n+1)
    (hp : p.Prime) (hop : Odd p)
    (hc : (n.primeFactors.card+1 : ℚ)/11550 ≤ 611/5000 + 1/(p:ℚ)) :
    p ∈ n.primeFactors := by
  by_contra hm
  have hn : 0 < (n : ℚ) := by exact_mod_cast Nat.zero_lt_of_lt h.1
  have hb := small_excess (S := insert p n.primeFactors) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact ⟨hp, hop⟩
    · exact ⟨Nat.prime_of_mem_primeFactors hq, odd_factor ho hq⟩)
  rw [sum_insert hm, card_insert_of_notMem hm, multiplier_ratio h he] at hb
  push_cast at hb
  linarith [show (0:ℚ) < 1 / (n : ℚ) by positivity]

/-- Removing a single factor of a multiplier-two solution determines it uniquely
from the remaining prime set by a positive even deficit. -/
theorem completion {n q : ℕ} (h : IsGiuga n) (ho : Odd n) (he : arithDeriv n = 2*n+1)
    (hq : q ∈ n.primeFactors) :
    let S := n.primeFactors.erase q
    let m := ∏ p ∈ S, p
    let d := 2*m - ∑ p ∈ S, m/p
    0 < d ∧ Even d ∧ d*q = m-1 := by
  intro S m d
  let X := ∑ p ∈ S, m/p
  have hqpos := Nat.pos_of_mem_primeFactors hq
  have hm : q*m = n := by
    dsimp only [m, S]
    rw [mul_prod_erase _ (fun p : ℕ => p) hq, Nat.prod_primeFactors_of_squarefree (giuga_squarefree h)]
  have hmp : 1 < m := by
    by_contra! hle
    rcases (show m = 0 ∨ m = 1 by omega) with hz | hz
    · rw [hz, mul_zero] at hm
      exact (Nat.zero_lt_of_lt h.1).ne hm
    · rw [hz, mul_one] at hm
      exact h.2.1 (hm ▸ Nat.prime_of_mem_primeFactors hq)
  have hx : q*X+m = 2*(q*m)+1 := by
    have ht : arithDeriv n = ∑ p ∈ n.primeFactors, n/p := by
      apply sum_congr rfl
      intro p hp
      rw [Nat.factorization_eq_one_of_squarefree (giuga_squarefree h)
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), one_mul]
    rw [ht, ← sum_erase_add _ _ hq] at he
    rw [hm, ← he]
    congr 1
    · dsimp only [X]
      rw [mul_sum]
      refine sum_congr rfl fun p hp => ?_
      have hd : p ∣ m := dvd_prod_of_mem (fun p : ℕ => p) hp
      rw [← Nat.mul_div_assoc _ hd, hm]
    · exact (show n / q = m by rw [← hm, Nat.mul_div_cancel_left _ hqpos]).symm
  have hde : d*q = m-1 := by
    change (2*m-X)*q = _
    rw [Nat.sub_mul]
    have h1 : 2*m*q = 2*(q*m) := by ring
    rw [h1, mul_comm X q]
    omega
  have hd : 0 < d := Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at hde; omega
  have hmo : Odd m := (Nat.odd_mul.mp (show Odd (q*m) by rwa [hm])).2
  have heven : Even (d*q) := by
    rw [hde, Nat.even_iff]
    rw [Nat.odd_iff] at hmo
    omega
  exact ⟨hd, (Nat.even_mul.mp heven).resolve_right (Nat.not_even_iff_odd.mpr (odd_factor ho hq)), hde⟩

/-- Rule out the unique possible completing prime when the multiplier is two. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ Odd p) → 1418 ≤ S.card → S.card % 8 = 2 →
    let m := ∏ p ∈ S, p
    let d := 2*m - ∑ p ∈ S, m/p
    0 < d → Even d → d ∣ m-1 →
    let q := (m-1)/d
    Odd q → (∀ p ∈ S, p < q) →
    (∀ p : ℕ, p.Prime → Odd p → (S.card + 2 : ℚ)/11550 ≤ 611/5000 + 1/(p:ℚ) →
      p ∈ insert q S) → ¬ q.Prime

/-- Higher even multipliers require an exponentially large prime set and a prescribed
residue for its cardinality modulo eight. -/
def H2 : Prop :=
  ∀ a : ℕ, 4 ≤ a → Even a → ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ Odd p) →
    11800000 * 64^(a-4) < S.card → S.card ≡ a+1 [MOD 8] →
    (∑ p ∈ S, (1 / (p : ℚ))) ≠ a + 1 / ((∏ p ∈ S, p : ℕ) : ℚ)

theorem main : H1 → H2 → OMA.R_oeis_a007850_R1.H2 := by
  intro h1 h2 n h ho hk hl
  obtain ⟨a, ha, he⟩ := (giuga_iff_multiplier (Nat.zero_lt_of_lt h.1)).mp h
  have hmod := giuga_mod_eight h ho he
  have hev : Even a := by
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at hk
    unfold Nat.ModEq at hmod
    omega
  exfalso
  rcases (show a = 2 ∨ 4 ≤ a by rw [Nat.even_iff] at hev; omega) with htwo | hlarge
  · subst a
    obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image n.primeFactors id
      (Finset.card_pos.mp (by omega))
    let S := n.primeFactors.erase q
    let m := ∏ p ∈ S, p
    let d := 2*m - ∑ p ∈ S, m/p
    have hcard : S.card + 1 = n.primeFactors.card := card_erase_add_one hq
    unfold Nat.ModEq at hmod
    obtain ⟨hd, hd2, hdq⟩ := completion h ho he hq
    change d*q = m-1 at hdq
    have hn : ((m-1)/d) = q := by rw [← hdq, Nat.mul_div_cancel_left _ hd]
    have hc := h1 S (fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2, odd_factor ho (mem_erase.mp hp).2⟩)
      (by omega) (by omega) hd hd2 ⟨q, hdq.symm⟩
    change Odd ((m-1)/d) → _ at hc

    rw [hn] at hc
    refine hc (odd_factor ho hq) ?_ ?_ (Nat.prime_of_mem_primeFactors hq)
    · intro p hp
      exact lt_of_le_of_ne (hmax p (mem_erase.mp hp).2) (mem_erase.mp hp).1
    · intro p hp hop hbound
      rw [show insert q S = n.primeFactors from insert_erase hq]
      apply forced_factor h ho he hp hop
      rw [← hcard, Nat.cast_add, Nat.cast_one]
      linarith
  · apply h2 a hlarge hev n.primeFactors (fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors hp, odd_factor ho hp⟩) (exponential_count h ho he hlarge) hmod
    rw [Nat.prod_primeFactors_of_squarefree (giuga_squarefree h)]
    exact multiplier_ratio h he

end OMA.R_oeis_a007850_R1_H2_R1
