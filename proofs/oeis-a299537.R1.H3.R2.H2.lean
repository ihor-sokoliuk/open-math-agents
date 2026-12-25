import OMAReductions.R_oeis_a299537_R1_H3_R2

/-!
# A triangular exponent bound and congruence filters

Credit: @ihor-sokoliuk

The finite list is obtained by factoring the smaller power out of the
linear form. Cauchy's inequality gives a joint bound, and reduction
modulo four and prime squares rules out candidates before testing the
entire remainder.
-/

-- Credit: @PieLord757 for the imported power-of-four and square lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d348defbabeb495818092e3f848e7da06209b801/reductions/oeis-a299537.R1.lean
open OMA.R_oeis_a299537_R1 (sq_mod4 le_of_sq_le)

namespace ScaledPairs

lemma square_filter {n u c z w : ℕ}
    (hs : n ^ 2 = u ^ 2 * (1 + c ^ 2) + z ^ 2 + w ^ 2) :
    ∀ p ∈ c.primeFactors, p % 4 = 3 → p ∣ n ^ 2 - u ^ 2 → p ^ 2 ∣ n ^ 2 - u ^ 2 := by
  intro p hp h3
  obtain ⟨hprime, hpc, _⟩ := Nat.mem_primeFactors.mp hp
  let _ : Fact p.Prime := ⟨hprime⟩
  have eq : n ^ 2 - u ^ 2 = u ^ 2 * c ^ 2 + (z ^ 2 + w ^ 2) := by
    rw [hs, mul_add, mul_one]
    omega
  rw [eq]
  have dd : p ^ 2 ∣ u ^ 2 * c ^ 2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpc 2) _
  intro h
  apply dvd_add dd
  have hpz : p ∣ z ^ 2 + w ^ 2 :=
    (Nat.dvd_add_iff_right ((dvd_pow_self p (by decide : 2 ≠ 0)).trans dd)).mpr h
  by_cases zero : z ^ 2 + w ^ 2 = 0
  · rw [zero]; exact dvd_zero _
  have even := Nat.eq_sq_add_sq_iff.mp (show ∃ x y : ℕ, z ^ 2 + w ^ 2 = x ^ 2 + y ^ 2
    from ⟨z, w, rfl⟩) p (Nat.mem_primeFactors.mpr ⟨hprime, hpz, zero⟩) h3
  obtain ⟨v, hv⟩ := even
  have hpos := one_le_padicValNat_of_dvd zero hpz
  exact (padicValNat_dvd_iff_le zero).mpr (by omega)

/-- At c=0 with even u, the odd factors n-u and n+u have no
common odd prime. Each factor therefore inherits the two-square test. -/
lemma zero_filter {n u z w : ℕ} (hn : Odd n) (hu : Even u)
    (hu2 : ∃ k : ℕ, u = 2 ^ k)
    (hs : n ^ 2 = u ^ 2 + z ^ 2 + w ^ 2) : (n - u) % 4 = 1 := by
  have le : u ≤ n := le_of_sq_le (by omega)
  have hn' := Nat.odd_iff.mp hn
  have hu' := Nat.even_iff.mp hu
  have eq : (n - u) * (n + u) = z ^ 2 + w ^ 2 := by
    have e : (n - u) * (n + u) + u ^ 2 = n ^ 2 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le le
      rw [hm, Nat.add_sub_cancel_left]
      ring
    omega
  have sub : ∃ x y : ℕ, n - u = x ^ 2 + y ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff]
    intro p hp h3
    obtain ⟨prime, pd, nz⟩ := Nat.mem_primeFactors.mp hp
    let _ : Fact p.Prime := ⟨prime⟩
    have nd : ¬ p ∣ n + u := by
      intro hd
      have h2 : p ∣ 2 * u := by
        have h := Nat.dvd_sub hd pd
        rwa [show n + u - (n - u) = 2 * u by omega] at h
      obtain ⟨k, hk⟩ := hu2
      rw [hk, ← pow_succ'] at h2
      have := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow h2)
      omega
    have even := Nat.eq_sq_add_sq_iff.mp ⟨z, w, eq⟩ p
      (Nat.mem_primeFactors.mpr ⟨prime, dvd_mul_of_dvd_left pd _, mul_ne_zero nz (by omega)⟩) h3
    rwa [padicValNat.mul nz (by omega), padicValNat.eq_zero_of_not_dvd nd, add_zero] at even
  obtain ⟨x, y, hxy⟩ := sub
  rcases sq_mod4 x with h | h <;> rcases sq_mod4 y with h' | h' <;> omega

lemma slopes (c j : ℕ) :
    c ∈ ({(4 ^ j - 1) / 3} ∪ (if 2 ≤ j then {4 ^ j - 3} else ∅) : Finset ℕ) ↔
    1 + 3 * c = 4 ^ j ∨ c + 3 = 4 ^ j := by
  have hmod : 4 ^ j % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  by_cases h : 2 ≤ j
  · have hbig : 4 ^ 2 ≤ (4 : ℕ) ^ j := Nat.pow_le_pow_right (by decide) h
    simp only [h, if_true, Finset.mem_union, Finset.mem_singleton]
    omega
  · interval_cases j <;> simp
    omega

lemma first_filter {n s i c j z w : ℕ} (hn : Odd n)
    (hc : 1 + 3 * c = 4 ^ j ∨ c + 3 = 4 ^ j)
    (hs : n ^ 2 = (s * 4 ^ i) ^ 2 * (1 + c ^ 2) + z ^ 2 + w ^ 2)
    (hs1 : s = 1) (hi : i = 0) : c = 0 := by
  simp only [hs1, hi, pow_zero, mul_one, one_pow, one_mul] at hs
  have hn' := Nat.odd_iff.mp hn
  cases j with
  | zero => rw [pow_zero] at hc; omega
  | succ j =>
    rw [pow_succ] at hc
    rcases sq_mod4 n with h | h <;> rcases sq_mod4 c with h' | h' <;>
      rcases sq_mod4 z with hz | hz <;> rcases sq_mod4 w with hw | hw <;> omega

/-- The Cauchy bound on x+3y is imposed on the sum of the two
exponents. Factoring this linear form produces the two slope lists. -/
lemma extract {s n x y z w i k : ℕ} (hs : 0 < s)
    (he : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2)
    (hp : x = s * 4 ^ i ∨ y = s * 4 ^ i) (hq : x + 3 * y = s * 4 ^ k) :
    ∃ j c : ℕ, i + j ≤ Nat.log 4 (Nat.sqrt (10 * n ^ 2) / s) ∧
      (1 + 3 * c = 4 ^ j ∨ c + 3 = 4 ^ j) ∧
      n ^ 2 = (s * 4 ^ i) ^ 2 * (1 + c ^ 2) + z ^ 2 + w ^ 2 := by
  have hik : i ≤ k := by
    have hm : s * 4 ^ i ≤ s * 4 ^ k := by omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp
      (Nat.le_of_mul_le_mul_left hm hs)
  have cap : k ≤ Nat.log 4 (Nat.sqrt (10 * n ^ 2) / s) := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [Nat.le_div_iff_mul_le hs, Nat.mul_comm, ← hq, Nat.le_sqrt']
    rw [← he]
    zify
    nlinarith [sq_nonneg (3 * (x : ℤ) - y), sq_nonneg (z : ℤ), sq_nonneg (w : ℤ)]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hik
  rw [pow_add, ← mul_assoc] at hq
  let u := s * 4 ^ i
  have hu : 0 < u := by unfold u; positivity
  change x + 3 * y = u * 4 ^ j at hq
  rcases hp with rfl | rfl
  · let c := 4 ^ j / 3
    have hc : 1 + 3 * c = 4 ^ j := by
      have hmod : 4 ^ j % 3 = 1 := by rw [Nat.pow_mod]; norm_num
      exact hmod ▸ Nat.mod_add_div (4 ^ j) 3
    change u + 3 * y = u * 4 ^ j at hq
    rw [← hc] at hq
    have hy : y = u * c := by nlinarith
    refine ⟨j, c, cap, Or.inl hc, ?_⟩
    rw [← he, hy]
    unfold u
    ring
  · change x + 3 * u = u * 4 ^ j at hq
    have hle : 3 ≤ 4 ^ j :=
      Nat.le_of_mul_le_mul_left (show u * 3 ≤ u * 4 ^ j by omega) hu
    let c := 4 ^ j - 3
    have hc : c + 3 = 4 ^ j := Nat.sub_add_cancel hle
    rw [← hc] at hq
    have hx : x = u * c := by nlinarith
    refine ⟨j, c, cap, Or.inr hc, ?_⟩
    rw [← he, hx]
    unfold u
    ring

end ScaledPairs

open ScaledPairs

theorem OMA.solution : OMA.R_oeis_a299537_R1_H3_R2.H2 := by
  intro n hn s scale
  have sp : 0 < s := by omega
  constructor
  · rintro ⟨x, y, z, w, he, ⟨i, hp⟩, k, hq⟩
    obtain ⟨j, c, cap, hc, hs⟩ := extract sp he hp hq
    refine ⟨i, j, cap, c, (slopes c j).mpr hc, ?_⟩
    intro u D R
    change n ^ 2 = D + z ^ 2 + w ^ 2 at hs
    have rem : R = z ^ 2 + w ^ 2 := by unfold R; omega
    refine ⟨by omega, first_filter hn hc hs, ?_, square_filter hs,
      Nat.eq_sq_add_sq_iff.mp ⟨z, w, rem⟩⟩
    intro zero even
    have two : ∃ k : ℕ, u = 2 ^ k := by
      unfold u
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      rcases scale with rfl | rfl
      · exact ⟨2 * i, one_mul _⟩
      · exact ⟨2 * i + 1, (pow_succ' _ _).symm⟩
    unfold D at hs
    simp only [zero, zero_pow (by decide : 2 ≠ 0), add_zero, mul_one] at hs
    exact zero_filter hn even two hs
  · rintro ⟨i, j, _, c, hc, h⟩
    let u := s * 4 ^ i
    let D := u ^ 2 * (1 + c ^ 2)
    change D ≤ n ^ 2 ∧ _ at h
    obtain ⟨le, _, _, _, prime⟩ := h
    obtain ⟨z, w, hw⟩ := Nat.eq_sq_add_sq_iff.mpr prime
    have he : n ^ 2 = u ^ 2 * (1 + c ^ 2) + z ^ 2 + w ^ 2 := by
      change n ^ 2 - D = z ^ 2 + w ^ 2 at hw
      change n ^ 2 = D + z ^ 2 + w ^ 2
      omega
    rcases (slopes c j).mp hc with h1 | h2
    · refine ⟨u, u * c, z, w, ?_, ⟨i, Or.inl rfl⟩, i + j, ?_⟩
      · rw [he]; ring
      · rw [pow_add, ← h1]; unfold u; ring
    · refine ⟨u * c, u, z, w, ?_, ⟨i, Or.inr rfl⟩, i + j, ?_⟩
      · rw [he]; ring
      · rw [pow_add, ← h2]; unfold u; ring

