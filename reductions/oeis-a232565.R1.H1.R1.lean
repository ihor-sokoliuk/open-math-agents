import OMAReductions.R_oeis_a232565_R1

-- Credit: @ihor-sokoliuk
/-!
# Periodic obstructions on the aligned difference progression

The progression and short-period obstruction come from the project discussion.
We impose no uniform bound on periods and need no finite covering assumption.
The aligned and Fermat cases are those of the parent reduction
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a232565.R1.lean
-/

namespace OMA.R_oeis_a232565_R1_H1_R1

open OMA.S_oeis_a232565

/-- The terms increase strictly, including the step across the change of
sign. For each divisor of a later term there is an exact test for whether
it already divides a specified earlier term. -/
def H1 : Prop :=
  ∀ N k P : ℕ, 0 < N → 0 < k → Odd P → P < 2^N →
    let F := fun t : ℕ => ((P : ℤ) - 2^(k + N*t)).natAbs
    ∀ s r : ℕ, 0 < r → 0 < F s ∧ F s < F (s+r) ∧
      ∀ d : ℕ, d ∣ F (s+r) → (d ∣ F s ↔ d ∣ (2^N)^r - 1)

/-- The initial term. The strict bound is needed because equality gives
absolute difference one, whereas the next candidate truncates to zero. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 < n → ∀ k : ℕ, IsLeast {j : ℕ | (cand n j).Prime} k →
    k+1 < 2^n ∧ ¬ (cand n (k+1)).Prime

/-- The separate Fermat endpoint. -/
def H3 : Prop :=
  ∀ n : ℕ, 6 < n → ∀ i : ℕ, IsLeast {j : ℕ | (cand n j).Prime} (2^i) →
    ¬ (Nat.fermatNumber i).Prime

/-- Only terms with no divisor of period at most their index require
further work. This leaves the period bound free to grow with t. -/
def H4 : Prop :=
  ∀ n : ℕ, 6 < n → ∀ k : ℕ, IsLeast {j : ℕ | (cand n j).Prime} k →
    ∀ t : ℕ, 0 < t →
      let x := ((cand n k : ℤ) - 2^(k + 2^n*t)).natAbs
      (∀ r : ℕ, 0 < r → r ≤ t → x.Coprime ((2^(2^n))^r - 1)) → ¬ x.Prime

theorem divisor_iff (P j d : ℕ) :
    d ∣ ((P : ℤ) - 2^j).natAbs ↔ Nat.ModEq d (2^j) P := by
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, Nat.modEq_iff_dvd]
  push_cast
  rfl

theorem odd_term (P j : ℕ) (hp : Odd P) (hj : 0 < j) :
    Odd ((P : ℤ) - 2^j).natAbs := by
  rw [← Nat.coprime_two_left, Nat.prime_two.coprime_iff_not_dvd, divisor_iff]
  have hd : 2 ∣ (2:ℕ)^j := dvd_pow_self 2 hj.ne'
  intro h
  exact hp.not_two_dvd_nat (Nat.modEq_zero_iff_dvd.mp
    (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))

/-- A modulus transports divisibility in both directions along its period.
It need not be prime. -/
theorem transport (N k P s r d : ℕ) (hd : d ∣ (2^N)^r - 1) :
    d ∣ ((P : ℤ) - 2^(k+N*s)).natAbs ↔ d ∣ ((P : ℤ) - 2^(k+N*(s+r))).natAbs := by
  rw [divisor_iff, divisor_iff]
  have hz : Nat.ModEq d 1 ((2^N)^r) :=
    (Nat.modEq_iff_dvd' (show 1 ≤ (2^N:ℕ)^r from Nat.one_le_pow r _ (by positivity))).mpr hd
  have ht : Nat.ModEq d (2^(k+N*s)) (2^(k+N*(s+r))) := by
    rw [Nat.mul_add, ← add_assoc, pow_add _ (k+N*s), pow_mul 2 N r]
    simpa only [mul_one] using hz.mul_left (2^(k+N*s))
  exact ⟨fun h => ht.symm.trans h, fun h => ht.trans h⟩

/-- Explicit infinite classes. Any divisor of a seed term propagates
with Euler period for that divisor. Even the entire seed can be used,
whether or not it is prime. -/
theorem seed_class (periods : H1) (N k P : ℕ) (hN : 0 < N) (hk : 0 < k)
    (hp : Odd P) (hP : P < 2^N) (s d : ℕ) (hd : 1 < d)
    (hs : d ∣ ((P:ℤ) - 2^(k+N*s)).natAbs) (j : ℕ) (hj : 0 < j) :
    IsComposite ((P:ℤ) - 2^(k+N*(s + d.totient*j))).natAbs := by
  have ho := odd_term P (k+N*s) hp (by omega)
  have cop : Nat.Coprime (2^N) d := (ho.coprime_two_left.of_dvd_right hs).pow_left _
  have mod : Nat.ModEq d 1 ((2^N)^(d.totient*j)) := by
    rw [pow_mul]
    simpa using ((Nat.ModEq.pow_totient cop).symm.pow j)
  have ht := (transport N k P s (d.totient*j) d mod.dvd').mp hs
  have pos : 0 < d.totient*j := Nat.mul_pos (Nat.totient_pos.mpr (by omega)) hj
  obtain ⟨hpos, lt, _⟩ := periods N k P hN hk hp hP s _ pos
  have small := (Nat.le_of_dvd hpos hs).trans_lt lt
  refine ⟨hd.trans small, fun prime => ?_⟩
  rcases (Nat.dvd_prime prime).mp ht with he | he
  · exact hd.ne' he
  exact small.ne he

theorem first_class (periods : H1) (N k P : ℕ) (hN : 0 < N) (hk : 0 < k)
    (hp : Odd P) (hP : P < 2^N) :
    let F := fun t : ℕ => ((P:ℤ) - 2^(k+N*t)).natAbs
    0 < (F 1).totient ∧ ∀ j : ℕ, 0 < j → IsComposite (F (1 + (F 1).totient*j)) := by
  intro F
  obtain ⟨pos, lt, _⟩ := periods N k P hN hk hp hP 0 1 (by decide)
  have h1 : 1 < F 1 := lt_of_le_of_lt pos lt
  exact ⟨Nat.totient_pos.mpr (by omega), seed_class periods N k P hN hk hp hP 1 _ h1 dvd_rfl⟩

/-- A prime later term is necessarily coprime to every period modulus
up to its index. In particular a failed coprimality test gives a proper
divisor, since the corresponding earlier term is positive and smaller. -/
theorem new_period (periods : H1) (N k P : ℕ) (hN : 0 < N) (hk : 0 < k)
    (hp : Odd P) (hP : P < 2^N) (t : ℕ)
    (prime : ((P:ℤ) - 2^(k+N*t)).natAbs.Prime) (r : ℕ) (hr : 0 < r) (hrt : r ≤ t) :
    ((P:ℤ) - 2^(k+N*t)).natAbs.Coprime ((2^N)^r - 1) := by
  obtain ⟨pos, lt, test⟩ := periods N k P hN hk hp hP (t-r) r hr
  rw [Nat.sub_add_cancel hrt] at lt test
  apply Nat.coprime_of_dvd
  intro q hq hqt hqr
  have hqs := (test q hqt).mpr hqr
  have small := (Nat.le_of_dvd pos hqs).trans_lt lt
  rcases (Nat.dvd_prime prime).mp hqt with eq | eq
  · exact hq.ne_one eq
  exact small.ne eq

/-- Quantitative consequence of the remaining coprimality conditions.
For any divisor h common to q-1 and the exponent N, a surviving prime
divisor q must satisfy h*t < q-1. -/
theorem period_lower (N t x q h : ℕ) (odd : Odd x)
    (avoid : ∀ r : ℕ, 0 < r → r ≤ t → x.Coprime ((2^N)^r - 1))
    (prime : q.Prime) (div : q ∣ x) (hn : h ∣ N) (hq : h ∣ q-1) :
    h*t < q-1 := by
  obtain ⟨a, ha⟩ := hn
  obtain ⟨r, hr⟩ := hq
  have pos : 0 < q-1 := by have := prime.one_lt; omega
  have hpos : 0 < h := Nat.pos_of_ne_zero fun z => by rw [hr, z, zero_mul] at pos; omega
  have rpos : 0 < r := Nat.pos_of_ne_zero fun z => by rw [hr, z, mul_zero] at pos; omega
  rw [hr]
  apply Nat.mul_lt_mul_of_pos_left _ hpos
  by_contra! le
  have cop : Nat.Coprime 2 q := odd.coprime_two_left.of_dvd_right div
  have pow := (Nat.ModEq.pow_totient cop).symm.pow a
  rw [one_pow, Nat.totient_prime prime, ← pow_mul] at pow
  have eq : (2^N)^r = (2:ℕ)^((q-1)*a) := by rw [← pow_mul, ha, hr, mul_right_comm]
  have hd : q ∣ (2^N)^r - 1 := by rw [eq]; exact pow.dvd'
  exact Nat.not_coprime_of_dvd_of_dvd prime.one_lt div hd (avoid r rpos le)

/-- The double-power base gives a uniform bound for every odd term
surviving all periods through t. -/
theorem large_divisors (n t x q : ℕ) (hn : 0 < n) (odd : Odd x)
    (avoid : ∀ r : ℕ, 0 < r → r ≤ t → x.Coprime ((2^(2^n))^r - 1))
    (prime : q.Prime) (div : q ∣ x) : 2*t+1 < q := by
  have qo := (odd.coprime_two_left.of_dvd_right div).odd_of_left
  have two : 2 ∣ q-1 := by rw [Nat.odd_iff] at qo; omega
  have := period_lower _ _ _ _ 2 odd avoid prime div (dvd_pow_self _ hn.ne') two
  omega

/-- Primality prevents natural subtraction from truncating, and k=0
would make the candidate an even number greater than two. -/
theorem parameters (n k : ℕ) (hn : 6 < n) (hp : (cand n k).Prime) :
    0 < k ∧ k < 2^n ∧ Odd (cand n k) ∧ cand n k + 2^k + 1 = 2^(2^n) := by
  have eq : cand n k + 2^k + 1 = 2^(2^n) := by
    have := hp.two_le
    unfold cand at *
    omega
  have hN : 0 < 2^n := by positivity
  have even : 2 ∣ (2:ℕ)^(2^n) := dvd_pow_self 2 hN.ne'
  have hk : 0 < k := by
    by_contra! h
    have zero : k = 0 := by omega
    subst k
    rw [pow_zero] at eq
    have big := Nat.lt_two_pow_self (n := 2^n)
    have hn' := Nat.lt_two_pow_self (n := n)
    have odd := hp.odd_of_ne_two (by omega)
    exact odd.not_two_dvd_nat (by omega)
  have less : k < 2^n := by
    by_contra! ge
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ge
    omega
  have evk : 2 ∣ (2:ℕ)^k := dvd_pow_self 2 hk.ne'
  exact ⟨hk, less, Nat.odd_iff.mpr (by omega), eq⟩

theorem aligned (N k m : ℕ) (hk : k < N) (div : N ∣ Nat.dist k m) :
    ∃ t : ℕ, m = k + N*t := by
  have le : k ≤ m := by
    by_contra! lt
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le lt.le] at div
    have := Nat.le_of_dvd (by omega : 0 < k-m) div
    omega
  rw [Nat.dist_eq_sub_of_le le] at div
  obtain ⟨t, eq⟩ := div
  exact ⟨t, by omega⟩

theorem at_zero (n k : ℕ) (hn : 6 < n) (hp : (cand n k).Prime) :
    IsComposite ((cand n k : ℤ) - 2^k).natAbs ↔
      k+1 < 2^n ∧ ¬ (cand n (k+1)).Prime := by
  obtain ⟨hk, less, _, eq⟩ := parameters n k hn hp
  have cast : (2:ℤ)^k = ↑((2:ℕ)^k) := by norm_cast
  rw [cast]
  by_cases h : k+1 < 2^n
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+2 ≤ 2^n by omega)
    rw [pow_succ, pow_succ] at le
    have pos := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k from hk)
    rw [pow_one] at pos
    have big : 1 < cand n k - 2^k := by omega
    have next : cand n (k+1) = cand n k - 2^k := by
      unfold cand
      rw [pow_succ]
      omega
    rw [Int.natAbs_natCast_sub_natCast_of_ge (by omega : 2^k ≤ cand n k), next]
    simp only [IsComposite, big, h, true_and]
  have edge : k+1 = 2^n := by omega
  rw [← edge, pow_succ] at eq
  rw [Int.natAbs_natCast_sub_natCast_of_le (by omega : cand n k ≤ 2^k),
    show 2^k - cand n k = 1 by omega]
  simp [IsComposite, h]

theorem at_endpoint (n i : ℕ) (hn : 6 < n) (hp : (cand n (2^i)).Prime) :
    IsComposite ((cand n (2^i) : ℤ) - 2^(2^n)).natAbs ↔ ¬ (Nat.fermatNumber i).Prime := by
  obtain ⟨_, _, _, eq⟩ := parameters _ _ hn hp
  have cast : (2:ℤ)^(2^n) = ↑((2:ℕ)^(2^n)) := by norm_cast
  have le : cand n (2^i) ≤ 2^(2^n) := by
    rw [← eq, Nat.add_assoc]
    exact Nat.le_add_right _ _
  rw [cast, Int.natAbs_natCast_sub_natCast_of_le le, ← eq, Nat.add_assoc,
    Nat.add_sub_cancel_left]
  change IsComposite (Nat.fermatNumber i) ↔ _
  exact and_iff_right (lt_trans (by decide) (Nat.two_lt_fermatNumber i))

/-- Exact reduction. The three outstanding statements are necessary as
well as sufficient. -/
theorem residual_iff (periods : H1) :
    OMA.R_oeis_a232565_R1.H1 ↔ H2 ∧ H3 ∧ H4 := by
  constructor
  · intro parent
    refine ⟨?_, ?_, ?_⟩
    · intro n hn k least
      exact (at_zero n k hn least.1).mp (parent n hn k least k (Or.inl (by simp)))
    · intro n hn i least
      exact (at_endpoint n i hn least.1).mp
        (parent n hn _ least _ (Or.inr ⟨rfl, i, rfl⟩))
    · intro n hn k least t _ _ _
      have div : 2^n ∣ Nat.dist k (k+2^n*t) := by
        rw [Nat.dist_eq_sub_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact dvd_mul_right _ _
      exact (parent n hn k least _ (Or.inl div)).2
  · rintro ⟨initial, endpoint, tail⟩ n hn k least m (div | ⟨rfl, i, rfl⟩)
    · obtain ⟨hk, less, odd, eq⟩ := parameters n k hn least.1
      obtain ⟨t, rfl⟩ := aligned _ _ m less div
      rcases Nat.eq_zero_or_pos t with rfl | pos
      · simpa using (at_zero n k hn least.1).mpr (initial n hn k least)
      have hN : 0 < 2^n := by positivity
      have hP : cand n k < 2^(2^n) := by
        rw [← eq]
        exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
      obtain ⟨p, lt, _⟩ := periods _ _ _ hN hk odd hP 0 t pos
      rw [zero_add] at lt
      refine ⟨lt_of_le_of_lt p lt, fun prime => ?_⟩
      exact tail n hn k least t pos
        (new_period periods _ _ _ hN hk odd hP t prime) prime
    · exact (at_endpoint n i hn least.1).mpr (endpoint n hn i least)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a232565_R1.H1 := by
  intro periods initial endpoint tail
  exact (residual_iff periods).mpr ⟨initial, endpoint, tail⟩

end OMA.R_oeis_a232565_R1_H1_R1
