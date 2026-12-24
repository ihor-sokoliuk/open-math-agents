import OMAReductions.R_OeisA5153_conjecture_R1_H2_R1

-- Credit: @ihor-sokoliuk

/-!
We use the no-gap, smoothness and tail lemmas of
reductions/OeisA5153.conjecture.R1.H2.R1.lean.
In the prime test at r we may count every divisor supported on primes
strictly below r, including divisors larger than r. A practical base b
already covers the tests through the sum of its divisors plus one.
-/

namespace OMA.R_OeisA5153_conjecture_R1_H2_R1_H2_R1

open Finset OMA.R_OeisA5153_conjecture_R1_H2_R1

/-- Prime tests with the full sum over divisors supported on earlier primes. -/
def H1 : Prop := ∀ q : ℕ, 0 < q →
    (∀ r ∈ q.primeFactors,
      r ≤ (∑ t ∈ q.divisors.filter (fun t => ∀ s ∈ t.primeFactors, s < r), t) + 1) →
    ∀ d ∈ q.divisors, d ≤ (∑ t ∈ q.divisors.filter (· < d), t) + 1

/-- Open prime-shift problem. The failure at n−3 has a single prime witness.
Only large prime factors of the remaining cofactor z need testing. -/
def H2 : Prop := ∀ n : ℕ, 7 ≤ n → Odd n → ¬ 3 ∣ n →
    ¬ (∃ p k m : ℕ, p.Prime ∧ 0 < m ∧ Odd m ∧ n = p + 2^k*m ∧
      ∀ r : ℕ, r.Prime → r ∣ m → r ≤ 2^(k+1)) →
    (∃ r ∈ (n-3).primeFactors,
      (∑ t ∈ (n-3).divisors.filter (fun t => ∀ s ∈ t.primeFactors, s < r), t) + 1 < r) →
    ∃ p k m z : ℕ, p.Prime ∧ p < n ∧ (2 ≤ k ∨ 3 ∣ n-p) ∧ 0 < m ∧ Odd m ∧
      (∀ r : ℕ, r.Prime → r ∣ m → r ≤ 2^(k+1)) ∧ n-p = 2^k*m*z ∧
      ∀ r ∈ z.primeFactors, (∑ t ∈ (2^k*m).divisors, t) + 1 < r →
        r ≤ (∑ t ∈ (n-p).divisors.filter (fun t => ∀ s ∈ t.primeFactors, s < r), t) + 1

theorem sum_mono {A B : Finset ℕ} (h : A ⊆ B) :
    (∑ i ∈ A, i) ≤ ∑ i ∈ B, i :=
  Finset.sum_le_sum_of_subset_of_nonneg h (by intros; omega)

theorem earlier_bound (q r : ℕ) :
    (∑ t ∈ q.divisors.filter (· < r), t) ≤
      ∑ t ∈ q.divisors.filter (fun t => ∀ s ∈ t.primeFactors, s < r), t := by
  apply sum_mono
  intro t ht
  obtain ⟨hd, hlt⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨hd, fun _ hs => lt_of_le_of_lt (Nat.le_of_mem_primeFactors hs) hlt⟩

/-- Either the practical base has a first divisor at least d, or its entire
divisor sum comes from divisors below d. -/
theorem base_gap {q b d : ℕ} (hq : 0 < q) (hb : 0 < b) (hdiv : b ∣ q)
    (good : Nat.IsPractical b) (hd : d ≤ (∑ t ∈ b.divisors, t) + 1) :
    d ≤ (∑ t ∈ q.divisors.filter (· < d), t) + 1 := by
  have sub : b.divisors ⊆ q.divisors := fun _ h =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp h).1.trans hdiv, hq.ne'⟩
  by_cases h : (b.divisors.filter (fun t => d ≤ t)).Nonempty
  · obtain ⟨r, hr, hmin⟩ := exists_min_image _ id h
    obtain ⟨hbr, hdr⟩ := mem_filter.mp hr
    refine hdr.trans (((noGap_iff hb).mpr good r hbr).trans (Nat.add_le_add_right
      (sum_mono ?_) 1))
    intro t ht
    obtain ⟨hbt, htr⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨sub hbt, lt_of_not_ge fun hdt =>
      (not_le_of_gt htr) (hmin t (mem_filter.mpr ⟨hbt, hdt⟩))⟩
  · refine hd.trans (Nat.add_le_add_right (sum_mono ?_) 1)
    intro t ht
    exact mem_filter.mpr ⟨sub ht, lt_of_not_ge fun hdt =>
      h ⟨t, mem_filter.mpr ⟨ht, hdt⟩⟩⟩

/-- Exact cutoff in the special case of a binary base. -/
theorem binary_sum (k : ℕ) : (∑ t ∈ (2^k : ℕ).divisors, t) + 1 = 2^(k+1) := by
  rw [Nat.sum_divisors_prime_pow (k := k) (f := fun x => x) Nat.prime_two]
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, pow_succ 2 (k+1)]
    omega

theorem support_iff (test : H1) {q : ℕ} (hq : 0 < q) :
    Nat.IsPractical q ↔ ∀ r ∈ q.primeFactors,
      r ≤ (∑ t ∈ q.divisors.filter (fun t => ∀ s ∈ t.primeFactors, s < r), t) + 1 := by
  refine ⟨fun good r hr => ?_, fun h => (noGap_iff hq).mp (test q hq h)⟩
  have hd := Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hr, hq.ne'⟩
  exact ((noGap_iff hq).mpr good r hd).trans (Nat.add_le_add_right (earlier_bound q r) 1)

theorem prime_iff (test : H1) {q : ℕ} (hq : 0 < q) :
    Nat.IsPractical q ↔ ∀ r ∈ q.primeFactors,
      r ≤ (∑ t ∈ q.divisors.filter (· < r), t) + 1 := by
  constructor
  · exact fun good r hr => (noGap_iff hq).mpr good r
      (Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hr, hq.ne'⟩)
  · exact fun h => (support_iff test hq).mpr fun r hr =>
      (h r hr).trans (Nat.add_le_add_right (earlier_bound q r) 1)

/-- A practical divisor b absorbs all tests up to its divisor sum plus one.
Every prime beyond this threshold must divide the complementary factor. -/
theorem cofactor_iff (test : H1) {q b z : ℕ} (hq : 0 < q) (hb : 0 < b)
    (good : Nat.IsPractical b) (he : q = b*z) :
    Nat.IsPractical q ↔ ∀ r ∈ z.primeFactors, (∑ t ∈ b.divisors, t) + 1 < r →
      r ≤ (∑ t ∈ q.divisors.filter (fun t => ∀ s ∈ t.primeFactors, s < r), t) + 1 := by
  rw [support_iff test hq]
  constructor
  · intro h r hr _
    exact h r (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      (Nat.dvd_of_mem_primeFactors hr).trans (show z ∣ q by rw [he]; exact dvd_mul_left ..), hq.ne'⟩)
  · intro h r hr
    by_cases hs : r ≤ (∑ t ∈ b.divisors, t) + 1
    · exact (base_gap hq hb ⟨z, he⟩ good hs).trans (Nat.add_le_add_right (earlier_bound q r) 1)
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hr
    rw [he] at hd
    rcases hp.dvd_mul.mp hd with hbr | hzr
    · have hle := single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors_self b hb.ne')
      change b ≤ ∑ t ∈ b.divisors, t at hle
      have := Nat.le_of_dvd hb hbr
      omega
    · have hz : z ≠ 0 := by intro h0; simp [h0] at he; omega
      exact h r (hp.mem_primeFactors hzr hz) (lt_of_not_ge hs)

theorem equivalent (test : H1) : H2 ↔ OMA.R_OeisA5153_conjecture_R1_H2_R1.H2 := by
  constructor
  · intro h n hn ho h3 hs hg
    have bad : ¬ Nat.IsPractical (n-3) := fun good => hg ((noGap_iff (by omega)).mpr good)
    rw [support_iff test (show 0 < n-3 by omega)] at bad
    push Not at bad
    obtain ⟨p,k,m,z,hp,hl,hc,hm,hodd,hsm,he,ht⟩ := h n hn ho h3 hs bad
    have hdiv : 2^k ∣ n-p := by rw [he]; exact (dvd_mul_right ..).trans (dvd_mul_right ..)
    have good := practical_smooth hm hodd hsm
    exact ⟨p, k, hp, hl, hc, hdiv, (tail_iff (by omega) hdiv).mpr
      ((cofactor_iff test (by omega) (by positivity) good he).mpr ht)⟩
  · intro h n hn ho h3 hs hg
    obtain ⟨r, hr, hbad⟩ := hg
    have bad : ¬ Nat.IsPractical (n-3) := fun good =>
      (not_le_of_gt hbad) ((support_iff test (by omega)).mp good r hr)
    obtain ⟨p,k,hp,hl,hc,hdiv,ht⟩ := h n hn ho h3 hs
      (fun hgap => bad ((noGap_iff (by omega)).mp hgap))
    have good := (tail_iff (by omega) hdiv).mp ht
    obtain ⟨z, hz⟩ := hdiv
    have smooth : ∀ r : ℕ, r.Prime → r ∣ 1 → r ≤ 2^(k+1) := by
      intro r hr h1
      exact (hr.ne_one (Nat.eq_one_of_dvd_one h1)).elim
    have he : n-p = 2^k * 1 * z := by simpa using hz
    have base := practical_smooth (by decide : 0 < 1) (by decide : Odd 1) smooth
    exact ⟨p, k, 1, z, hp, hl, hc, by decide, by decide, smooth, he,
      (cofactor_iff test (by omega) (by positivity) base he).mp good⟩

theorem main : H1 → H2 → OMA.R_OeisA5153_conjecture_R1_H2_R1.H2 :=
  fun test => (equivalent test).mp

end OMA.R_OeisA5153_conjecture_R1_H2_R1_H2_R1
