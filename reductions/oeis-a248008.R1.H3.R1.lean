import OMAReductions.R_oeis_a248008_R1

/-!
A248008, the residual case of the reduction by @Alexander39t51 (PR #111505).
Credit: @ihor-sokoliuk
The linear divisor observation in team note 2321881 by @MBimrose motivates the fresh-prime
part of the test. We allow the largest prime of m to divide n, with arbitrary
exponents on both sides. The exponent in m is written e+1 throughout.

For each cofactor a, first enumerate h among the divisors of n. Then the
remaining searches are bounded. Only H1, existence of a successful cofactor
under the two original exclusions and the additional square exclusion, is open.
H2 is an unconditional arithmetic test with a single exceptional family.
-/

namespace OMA.R_oeis_a248008_R1_H3_R1

open ArithmeticFunction

def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  (∀ D : ℕ, n < D → Nat.Coprime D n → ¬ D ∣ sigma 1 n) →
  (∀ p : ℕ, p.Prime → ¬ p ∣ n → ¬ p + n ∣ (n - 1) * sigma 1 n) →
  ¬ n ∣ sigma 1 (n * n) →
  ∃ a h : ℕ, 0 < a ∧ h ∣ n ∧
    let C := sigma 1 (a * h)
    let K := C * (n * n + a)
    ∃ p b e : ℕ, p.Prime ∧ p ≤ K ∧ b ≤ Nat.log p n ∧ e ≤ Nat.log p ((K - 1) / a) ∧
      n = h * p ^ b ∧ ¬ p ∣ h ∧ ¬ p ∣ a ∧ (∀ q ∈ a.primeFactors, q < p) ∧
      (e = 0 ∧ b = 0 → 1 < a ∧ a ≠ n) ∧
      let D := a * p ^ (e+1) + n
      let Q := if e = 0 ∧ b = 0 then Nat.dist a n else n * p ^ (b+1) + a
      a * p ^ e < C * (n * p ^ b + a) ∧
      p ^ (D.factorization p) ∣ C ∧
      D ∣ C * Nat.gcd ((p ^ (e+1+b+1) - 1) / (p - 1)) Q

def H2 : Prop := ∀ a h n p b e : ℕ, 0 < a → 0 < n → n = h * p ^ b →
  p.Prime → ¬ p ∣ a → ¬ p ∣ h →
  let C := sigma 1 (a * h)
  let K := C * (n * n + a)
  let D := a * p ^ (e+1) + n
  let Q := if e = 0 ∧ b = 0 then Nat.dist a n else n * p ^ (b+1) + a
  D ∣ sigma 1 (a * p ^ (e+1) * n) ↔
    (p ≤ K ∨ e = 0 ∧ b = 0 ∧ a = n) ∧
    e ≤ Nat.log p ((K - 1) / a) ∧
    a * p ^ e < C * (n * p ^ b + a) ∧
    p ^ (D.factorization p) ∣ C ∧
    D ∣ C * Nat.gcd ((p ^ (e+1+b+1) - 1) / (p - 1)) Q

lemma maximal_power {m : ℕ} (hm : 1 < m) :
    ∃ a p e : ℕ, m = a * p ^ (e+1) ∧ 0 < a ∧ p.Prime ∧ ¬ p ∣ a ∧
      ∀ q ∈ a.primeFactors, q < p := by
  have hs := Nat.nonempty_primeFactors.mpr hm
  let p := m.primeFactors.max' hs
  have hp : p ∈ m.primeFactors := Finset.max'_mem _ _
  obtain ⟨hpp, hd, hm0⟩ := Nat.mem_primeFactors.mp hp
  have ht : ¬p ∣ ordCompl[p] m := Nat.not_dvd_ordCompl hpp hm0
  refine ⟨ordCompl[p] m, p, m.factorization p - 1, ?_, Nat.ordCompl_pos p hm0, hpp, ht, ?_⟩
  · rw [Nat.sub_add_cancel (hpp.factorization_pos_of_dvd hm0 hd),
      mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
  · intro q hq
    obtain ⟨hq', hqd, _⟩ := Nat.mem_primeFactors.mp hq
    have hqm := Nat.mem_primeFactors.mpr ⟨hq', hqd.trans (Nat.ordCompl_dvd m p), hm0⟩
    exact lt_of_le_of_ne (Finset.le_max' _ _ hqm) (fun eq => ht (eq ▸ hqd))

/-- In the exceptional linear family every prime above n works. -/
lemma square_exit {n : ℕ} (hn : 0 < n) (hs : n ∣ sigma 1 (n*n)) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m*n) := by
  obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes (n+1)
  have hnp : ¬p ∣ n := fun h => Nat.not_le_of_lt hpn (Nat.le_of_dvd hn h)
  have hc : Nat.Coprime (n*n) p :=
    (hp.coprime_iff_not_dvd.mpr (fun h => (hp.dvd_mul.mp h).elim hnp hnp)).symm
  refine ⟨n*p, Nat.mul_pos hn hp.pos, ?_⟩
  rw [show n*p*n = (n*n) * p by ring, isMultiplicative_sigma.map_mul_of_coprime hc,
    show sigma 1 p = p+1 by
      simpa [Finset.sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp,
    show n*p+n = n*(p+1) by ring]
  exact Nat.mul_dvd_mul_right hs _

lemma linear_restrictions {n a p : ℕ} (hn : 1 ≤ n) (ha : 0 < a) (hp : p.Prime)
    (hpn : ¬p ∣ n)
    (hB : ∀ r : ℕ, r.Prime → ¬ r ∣ n → ¬ r+n ∣ (n-1) * sigma 1 n)
    (hs : ¬n ∣ sigma 1 (n*n))
    (hw : a * p + n ∣ sigma 1 (a*n) * Nat.gcd (p+1) (Nat.dist a n)) :
    1 < a ∧ a ≠ n := by
  constructor
  · by_contra! ha1
    have h1 : a = 1 := by omega
    have h' := hw.trans (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _))
    apply hB p hp hpn
    simpa only [h1, one_mul, Nat.dist_eq_sub_of_le hn, mul_comm (sigma 1 n)] using h'
  · intro han
    subst n
    apply hs
    have hh := hw.trans (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _))
    rw [show a*p+a = a*(p+1) by ring] at hh
    exact (Nat.mul_dvd_mul_iff_right (Nat.succ_pos p)).mp hh

/-- The first exclusion removes m=1. The second removes a fresh prime
when its cofactor and exponent both equal one. -/
theorem search_of_core (ht : H2) (htarget : OMA.R_oeis_a248008_R1.H3) : H1 := by
  intro n hn hA hB hs
  obtain ⟨m, hm, hw⟩ := htarget n hn hA hB
  have hm1 : 1 < m := by
    by_contra! hm'
    have h1 : m = 1 := by omega
    apply hA (1+n) (by omega) (Nat.coprime_add_self_left.mpr (by simp))
    simpa only [h1, one_mul] using hw
  obtain ⟨a, p, e, rfl, ha, hp, hpa, hmax⟩ := maximal_power hm1
  let b := n.factorization p
  let h := ordCompl[p] n
  have hn' : n = h * p ^ b := by
    rw [mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  have hph : ¬p ∣ h := Nat.not_dvd_ordCompl hp (by omega)
  have hb : b ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (Nat.ordProj_le p (by omega))
  obtain ⟨hpK, heK, hpow, hpay, hd⟩ := (ht a h n p b e ha hn hn' hp hpa hph).mp hw
  have hl : e = 0 ∧ b = 0 → 1 < a ∧ a ≠ n := by
    intro h0
    have he0 := h0.1
    have hb0 := h0.2
    have hhn : h = n := by simpa only [hb0, pow_zero, mul_one] using hn'.symm
    apply linear_restrictions hn ha hp (hhn ▸ hph) hB hs
    have hsum : (p ^ (0+1+0+1) - 1) / (p-1) = p+1 := by
      rw [← geom_sum_mul_of_one_le hp.one_le, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]
      simp [Finset.sum_range_succ, add_comm]
    rw [if_pos h0, he0, hb0, hhn, hsum] at hd
    simpa using hd
  have hpK' := hpK.resolve_right (fun he => (hl ⟨he.1, he.2.1⟩).2 he.2.2)
  exact ⟨a, h, ha, Nat.ordCompl_dvd n p, p, b, e, hp, hpK', hb, heK, hn', hph, hpa, hmax,
    hl, hpow, hpay, hd⟩

theorem main : H1 → H2 → OMA.R_oeis_a248008_R1.H3 := by
  intro hsearch ht n hn hA hB
  by_cases hs : n ∣ sigma 1 (n*n)
  · exact square_exit hn hs
  obtain ⟨a, h, ha, _, p, b, e, hp, hpK, _, heK, hn', hph, hpa, _, _, hpow, hpay, hd⟩ :=
    hsearch n hn hA hB hs
  exact ⟨a * p ^ (e+1), Nat.mul_pos ha (pow_pos hp.pos _),
    (ht a h n p b e ha hn hn' hp hpa hph).mpr ⟨Or.inl hpK, heK, hpow, hpay, hd⟩⟩

end OMA.R_oeis_a248008_R1_H3_R1

