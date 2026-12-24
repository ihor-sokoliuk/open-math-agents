import OMAReductions.R_mo_509684_R2

/-!
# Exact multiplicity test and two digit-sum bounds

The parent of @bigdegenenergy uses a finite set of distinct proper
prime-power divisors at each offset. The exponents count all those
divisors, except that a prime power must not count itself. At offsets
one and three all prime factors are at least three and five respectively.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_mo_509684_R2_H2_R1

open Finset ArithmeticFunction

/-- Open problem on a sparse set of primes. Both exponential bounds
are necessary and there is no choice of witness sets left. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, B < p ∧ 257 ≤ p ∧ p.Prime ∧
    let D := 2 ^ (Nat.digits 2 p).sum
    3 ^ (D - 1) ≤ 2 * p - 1 ∧ 5 ^ (D - 3) ≤ 2 * p - 3 ∧
    ∀ j : ℕ, 0 < j → j < D →
      let x := 2 * p - j
      D - j ≤ (x.factorization.sum fun _ k => k) - (if IsPrimePow x then 1 else 0)

/-- Proper prime powers include each distinct positive exponent up to
the corresponding valuation, with the top divisor removed. -/
def H2 : Prop :=
  ∀ x : ℕ, (x.properDivisors.filter IsPrimePow).card =
    cardFactors x - (if IsPrimePow x then 1 else 0)

theorem offset_iff (hc : H2) (x k : ℕ) :
    (∃ s : Finset ℕ, k ≤ s.card ∧
      ∀ q ∈ s, 1 < q ∧ q < x ∧ q ∣ x ∧
        ∃ r e : ℕ, r.Prime ∧ 0 < e ∧ q = r ^ e) ↔
    k ≤ (x.factorization.sum fun _ e => e) - (if IsPrimePow x then 1 else 0) := by
  rw [← cardFactors_eq_sum_factorization, ← hc x]
  constructor
  · rintro ⟨s, hs, hq⟩
    apply hs.trans
    apply card_le_card
    intro q h
    obtain ⟨_, hlt, hd, r, e, hr, he, hpow⟩ := hq q h
    exact mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨hd, hlt⟩,
      (isPrimePow_nat_iff q).mpr ⟨r, e, hr, he, hpow.symm⟩⟩
  · intro h
    refine ⟨_, h, fun q hq => ?_⟩
    obtain ⟨hd, hp⟩ := mem_filter.mp hq
    obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp hd
    obtain ⟨r, e, hr, he, hpow⟩ := (isPrimePow_nat_iff q).mp hp
    exact ⟨hp.one_lt, hlt, hd, r, e, hr, he, hpow.symm⟩

theorem multiplicity_bound {x b k : ℕ} (hx : 0 < x) (hb : 0 < b)
    (hk : k ≤ (x.factorization.sum fun _ e => e) - (if IsPrimePow x then 1 else 0))
    (h : ∀ q : ℕ, q.Prime → q ∣ x → b ≤ q) : b ^ k ≤ x := by
  have hlist (l : List ℕ) (hl : ∀ q ∈ l, b ≤ q) : b ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hl a (by simp)) (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
  have hm : k ≤ x.primeFactorsList.length := by
    rw [← cardFactors_eq_sum_factorization, cardFactors_apply] at hk
    exact hk.trans (Nat.sub_le _ _)
  apply (Nat.pow_le_pow_right hb hm).trans
  have he := hlist x.primeFactorsList fun q hq =>
    h q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)
  rwa [Nat.prod_primeFactorsList hx.ne'] at he

theorem sparsity (p D : ℕ) (hp0 : 257 ≤ p) (hp : p.Prime)
    (h : ∀ j : ℕ, 0 < j → j < D →
      let x := 2 * p - j
      D - j ≤ (x.factorization.sum fun _ k => k) - (if IsPrimePow x then 1 else 0)) :
    3 ^ (D - 1) ≤ 2 * p - 1 ∧ 5 ^ (D - 3) ≤ 2 * p - 3 := by
  constructor
  · by_cases h1 : 1 < D
    · apply multiplicity_bound (by omega) (by decide) (h 1 (by decide) h1)
      intro q hq hd
      have h2 := hq.two_le
      by_contra! hlt
      have he : q = 2 := by omega
      subst q
      omega
    · rw [show D - 1 = 0 by omega, pow_zero]
      omega
  · by_cases h3 : 3 < D
    · apply multiplicity_bound (by omega) (by decide) (h 3 (by decide) h3)
      intro q hq hd
      have h2 := hq.two_le
      have hnd : ¬ 3 ∣ p := fun hdiv =>
        (show p ≠ 3 by omega) ((hp.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp hdiv)
      by_contra! hlt
      interval_cases q <;> omega
    · rw [show D - 3 = 0 by omega, pow_zero]
      omega

theorem main : H1 → H2 → OMA.R_mo_509684_R2.H2 := by
  intro h hc p _ _ _
  obtain ⟨P, hPp, _, hP, _, _, htest⟩ := h p
  refine ⟨P, hPp, hP, ?_⟩
  intro j hj hj'
  exact (offset_iff hc _ _).mpr (htest j hj hj')

/-- The seed and the growth step also give arbitrarily large candidates
passing the exact test, including both digit-sum restrictions. -/
theorem converse (h : OMA.R_mo_509684_R2.H2) (hc : H2) : H1 := by
  intro B
  have grow : ∃ p : ℕ, B < p ∧ 257 ≤ p ∧ p.Prime ∧
      ∀ j : ℕ, 0 < j → j < 2 ^ (Nat.digits 2 p).sum →
        ∃ s : Finset ℕ, 2 ^ (Nat.digits 2 p).sum - j ≤ s.card ∧
          ∀ q ∈ s, 1 < q ∧ q < 2 * p - j ∧ q ∣ 2 * p - j ∧
            ∃ r e : ℕ, r.Prime ∧ 0 < e ∧ q = r ^ e := by
    induction B with
    | zero =>
      refine ⟨257, by decide, le_rfl, by norm_num, ?_⟩
      rw [show 2 ^ (Nat.digits 2 257).sum = 4 by decide]
      exact OMA.R_mo_509684_R2.seed_certificate
    | succ B ih =>
      obtain ⟨p, hpB, hp0, hp, hpj⟩ := ih
      obtain ⟨P, hPp, hP, hPj⟩ := h p hp0 hp hpj
      exact ⟨P, by omega, by omega, hP, hPj⟩
  obtain ⟨p, hpB, hp0, hp, hpj⟩ := grow
  let D := 2 ^ (Nat.digits 2 p).sum
  have htest : ∀ j : ℕ, 0 < j → j < D →
      let x := 2 * p - j
      D - j ≤ (x.factorization.sum fun _ k => k) - (if IsPrimePow x then 1 else 0) :=
    fun j hj hj' => (offset_iff hc _ _).mp (hpj j hj hj')
  have hb := sparsity p D hp0 hp htest
  exact ⟨p, hpB, hp0, hp, hb.1, hb.2, htest⟩

end OMA.R_mo_509684_R2_H2_R1

