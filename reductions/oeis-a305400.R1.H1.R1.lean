import OMAReductions.R_oeis_a305400_R1

-- Reduction oeis-a305400.R1.H1.R1 of step oeis-a305400.R1.H1
-- Credit: @ihor-sokoliuk

/-!
For the lower half of @green1052's split of @max-otc's statement, there
are two possible failures of the real lower limit. Empty natural fibers
give zero, and an unbounded set of eventual real lower bounds also has
supremum zero in Lean. The second issue requires bounded recurrence.

Write P_n for the primorial and q_n for the zero-indexed n-th prime.
We also isolate a fixed multiplicity factor and a forced initial segment
of the prime support along arbitrarily late witnesses.
-/

namespace OMA.R_oeis_a305400_R1_H1_R1

open OMA.S_oeis_a305400 Filter Finset

/-- A product of n distinct primes is at least the n-th primorial. -/
def H1 : Prop :=
  ∀ s : Finset ℕ, (∀ q ∈ s, Nat.Prime q) → primorialSeq s.card ≤ ∏ q ∈ s, q

/-- Eventual nonemptiness of the fibers defining A073918. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∃ p : ℕ, p.Prime ∧ (p - 1).primeFactors.card = n

/-- Prime products with a fixed multiplier, all small primes prescribed,
and all remaining factors in a controlled range, at unbounded cardinalities. -/
def H3 : Prop :=
  ∃ K r : ℕ, 0 < r ∧ r < K ∧
    ∀ N : ℕ, ∃ s : Finset ℕ, N ≤ s.card ∧ (∀ q ∈ s, Nat.Prime q) ∧
      (∀ q : ℕ, q.Prime → K * q ≤ Nat.nth Nat.Prime s.card → q ∈ s) ∧
      (∀ q ∈ s, q < K * Nat.nth Nat.Prime (s.card - 1)) ∧
      Nat.Prime (r * (∏ q ∈ s, q) + 1) ∧
      r * (∏ q ∈ s, q) + 1 ≤ K * primorialSeq s.card

theorem pos (n : ℕ) : 0 < primorialSeq n :=
  prod_pos (fun i _ => (Nat.prime_nth_prime i).pos)

theorem primorial_step (n : ℕ) : primorialSeq (n + 1) = primorialSeq n * Nat.nth Nat.Prime n :=
  prod_range_succ _ _

theorem least_mem {n : ℕ} (h : ∃ p : ℕ, p.Prime ∧ (p - 1).primeFactors.card = n) :
    (A073918 n).Prime ∧ (A073918 n - 1).primeFactors.card = n :=
  Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ (p - 1).primeFactors.card = n}) h

theorem bound (compare : H1) {p : ℕ} (hp : p.Prime) :
    primorialSeq (p-1).primeFactors.card < p := by
  have h := compare (p-1).primeFactors fun _ h => (Nat.mem_primeFactors.mp h).1
  have hp2 := hp.two_le
  have := h.trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd (p-1)))
  omega

/-- A missing prime q would give n+1 distinct factors of product
less than q K P_n. Conversely deleting any member leaves n−1 factors. -/
theorem factor_range (compare : H1) (K : ℕ) (s : Finset ℕ)
    (prime : ∀ q ∈ s, Nat.Prime q) (small : (∏ q ∈ s, q) < K * primorialSeq s.card) :
    (∀ q : ℕ, q.Prime → K * q ≤ Nat.nth Nat.Prime s.card → q ∈ s) ∧
    (∀ q ∈ s, q < K * Nat.nth Nat.Prime (s.card - 1)) := by
  constructor
  · intro q hq low
    by_contra out
    have h := compare (insert q s) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | h
      · exact hq
      · exact prime _ h)
    rw [card_insert_of_notMem out, primorial_step, prod_insert out] at h
    have strict := h.trans_lt (Nat.mul_lt_mul_of_pos_left small hq.pos)
    have other := Nat.mul_le_mul_left (primorialSeq s.card) low
    exact strict.not_ge (calc
      q * (K * primorialSeq s.card) = primorialSeq s.card * (K * q) := by ring
      _ ≤ _ := other)
  · intro q hq
    have h := compare (s.erase q) fun p hp => prime p (mem_of_mem_erase hp)
    rw [card_erase_of_mem hq] at h
    have hpos : 0 < s.card := card_pos.mpr ⟨q, hq⟩
    have eq : primorialSeq s.card =
        primorialSeq (s.card-1) * Nat.nth Nat.Prime (s.card-1) := by
      simpa only [Nat.sub_add_cancel hpos] using primorial_step (s.card-1)
    have le : q * primorialSeq (s.card-1) ≤ ∏ p ∈ s, p := by
      exact (Nat.mul_le_mul_left q h).trans_eq (mul_prod_erase s (fun p => p) hq)
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (primorialSeq (s.card-1)))
    calc
      _ < K * primorialSeq s.card := le.trans_lt small
      _ = _ := by rw [eq]; ring

/-- One of finitely many multipliers occurs at unbounded indices. -/
theorem recurring {K : ℕ} (P : ℕ → ℕ → Prop)
    (available : ∀ N : ℕ, ∃ r < K, ∃ n ≥ N, P r n) :
    ∃ r < K, ∀ N : ℕ, ∃ n ≥ N, P r n := by
  classical
  by_contra! h
  choose! stop past using h
  obtain ⟨r, hr, n, hn, hit⟩ := available ((range K).sup stop)
  exact past r hr n ((Finset.le_sup (f := stop) (mem_range.mpr hr)).trans hn) hit

theorem recurrence_iff (compare : H1) :
    (∃ K : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∃ p : ℕ,
      p.Prime ∧ (p - 1).primeFactors.card = n ∧ p ≤ K * primorialSeq n) ↔ H3 := by
  constructor
  · rintro ⟨K, hits⟩
    let P := fun r n : ℕ => 0 < r ∧ ∃ s : Finset ℕ, s.card = n ∧
      (∀ q ∈ s, Nat.Prime q) ∧ Nat.Prime (r * (∏ q ∈ s, q) + 1) ∧
      r * (∏ q ∈ s, q) + 1 ≤ K * primorialSeq s.card
    have available : ∀ N : ℕ, ∃ r < K, ∃ n ≥ N, P r n := by
      intro N
      obtain ⟨n, hn, p, hp, hc, hsize⟩ := hits N
      let s := (p-1).primeFactors
      have prime : ∀ q ∈ s, Nat.Prime q := fun _ h => (Nat.mem_primeFactors.mp h).1
      obtain ⟨r, hr⟩ := Nat.prod_primeFactors_dvd (p-1)
      change p - 1 = (∏ q ∈ s, q) * r at hr
      have hp2 := hp.two_le
      have eq : r * (∏ q ∈ s, q) + 1 = p := by
        rw [Nat.mul_comm, ← hr]
        omega
      have rpos : 0 < r := by
        by_contra! hz
        rw [show r = 0 by omega, zero_mul] at eq
        omega
      have rlt : r < K := by
        by_contra! hkr
        have low := Nat.mul_le_mul hkr (compare s prime)
        rw [show s.card = n from hc] at low
        omega
      refine ⟨r, rlt, n, hn, rpos, s, hc, prime, ?_, ?_⟩
      · rwa [eq]
      · rwa [eq, show s.card = n from hc]
    obtain ⟨r, hr, often⟩ := recurring P available
    obtain ⟨_, _, rpos, _⟩ := often 0
    refine ⟨K, r, rpos, hr, ?_⟩
    intro N
    obtain ⟨n, hn, _, s, hs, prime, hp, hsize⟩ := often N
    have small : (∏ q ∈ s, q) < K * primorialSeq s.card := by
      have h := Nat.mul_le_mul_right (∏ q ∈ s, q) (show 1 ≤ r from rpos)
      rw [one_mul] at h
      omega
    obtain ⟨lo, hi⟩ := factor_range compare K s prime small
    exact ⟨s, by omega, prime, lo, hi, hp, hsize⟩
  · rintro ⟨K, r, rpos, hr, often⟩
    refine ⟨K, ?_⟩
    intro N
    obtain ⟨s, large, prime, lo, _, hp, hsize⟩ := often (max N (K*K))
    have sub : r.primeFactors ⊆ s := by
      intro q hq
      obtain ⟨hqprime, hd, _⟩ := Nat.mem_primeFactors.mp hq
      apply lo q hqprime
      have hqK := (Nat.le_of_dvd rpos hd).trans hr.le
      have high := Nat.add_two_le_nth_prime s.card
      exact (Nat.mul_le_mul_left K hqK).trans (by omega)
    refine ⟨s.card, by omega, _, hp, ?_, hsize⟩
    have posprod : 0 < ∏ q ∈ s, q := prod_pos fun q hq => (prime q hq).pos
    rw [Nat.add_sub_cancel, Nat.primeFactors_mul rpos.ne' posprod.ne',
      Nat.primeFactors_prod prime, Finset.union_eq_right.mpr sub]

/-- For this real liminf, the lower bound is equivalent to eventual
existence together with a fixed multiple hit arbitrarily late. -/
theorem lower_iff (compare : H1) :
    OMA.R_oeis_a305400_R1.H1 ↔ H2 ∧
    (∃ K : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∃ p : ℕ,
      p.Prime ∧ (p - 1).primeFactors.card = n ∧ p ≤ K * primorialSeq n) := by
  let f := fun n : ℕ => (A073918 n : ℝ) / (primorialSeq n : ℝ)
  let S := {x : ℝ | ∀ᶠ n in atTop, x ≤ f n}
  have den (n : ℕ) : 0 < (primorialSeq n : ℝ) := by exact_mod_cast pos n
  have nonempty : S.Nonempty := by
    refine ⟨0, Eventually.of_forall fun n => ?_⟩
    dsimp [f]
    positivity
  unfold OMA.R_oeis_a305400_R1.H1
  rw [Filter.liminf_eq]
  change 1 ≤ sSup S ↔ _
  constructor
  · intro lower
    have bdd : BddAbove S := by
      by_contra hu
      rw [Real.sSup_of_not_bddAbove hu] at lower
      norm_num at lower
    obtain ⟨x, hx, xpos⟩ := exists_lt_of_lt_csSup nonempty (lt_of_lt_of_le zero_lt_one lower)
    obtain ⟨N, fromN⟩ := eventually_atTop.mp (show ∀ᶠ n in atTop, x ≤ f n from hx)
    have existsFrom : ∀ n ≥ N, ∃ p : ℕ, p.Prime ∧ (p - 1).primeFactors.card = n := by
      intro n hn
      by_contra h
      have empty : {p : ℕ | p.Prime ∧ (p - 1).primeFactors.card = n} = ∅ := by
        exact Set.eq_empty_of_forall_notMem (fun p hp => h ⟨p, hp⟩)
      have hf : f n = 0 := by simp [f, A073918, empty, Nat.sInf_empty]
      exact xpos.not_ge ((fromN n hn).trans hf.le)
    refine ⟨⟨N, existsFrom⟩, ?_⟩
    obtain ⟨b, hb⟩ := bdd
    obtain ⟨K, hK⟩ := exists_nat_gt b
    refine ⟨K, ?_⟩
    intro M
    have hit : ∃ n ≥ max M N, f n < (K : ℝ) := by
      by_contra! miss
      exact hK.not_ge (hb (show (K : ℝ) ∈ S from eventually_atTop.mpr ⟨max M N, miss⟩))
    obtain ⟨n, hn, hnK⟩ := hit
    obtain ⟨hp, hc⟩ := least_mem (existsFrom n (by omega))
    refine ⟨n, by omega, A073918 n, hp, hc, ?_⟩
    have le : (A073918 n : ℝ) ≤ (K : ℝ) * primorialSeq n := (div_le_iff₀ (den n)).mp hnK.le
    exact_mod_cast le
  · rintro ⟨⟨N, all⟩, K, often⟩
    apply le_csSup
    · refine ⟨(K : ℝ), ?_⟩
      intro x hx
      obtain ⟨M, hxM⟩ := eventually_atTop.mp (show ∀ᶠ n in atTop, x ≤ f n from hx)
      obtain ⟨n, hn, p, hp, hc, hs⟩ := often M
      have le : A073918 n ≤ p :=
        Nat.sInf_le (s := {q : ℕ | q.Prime ∧ (q-1).primeFactors.card = n}) ⟨hp, hc⟩
      apply (hxM n hn).trans
      apply (div_le_iff₀ (den n)).mpr
      exact_mod_cast le.trans hs
    · apply eventually_atTop.mpr
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨hp, hc⟩ := least_mem (all n hn)
      have h := bound compare hp
      rw [hc] at h
      apply (le_div_iff₀ (den n)).mpr
      rw [one_mul]
      exact_mod_cast h.le

theorem main : H1 → H2 → H3 → OMA.R_oeis_a305400_R1.H1 := by
  intro compare existsLate products
  exact (lower_iff compare).mpr ⟨existsLate, (recurrence_iff compare).mpr products⟩

theorem necessary (compare : H1) (h : OMA.R_oeis_a305400_R1.H1) : H2 ∧ H3 := by
  obtain ⟨late, hits⟩ := (lower_iff compare).mp h
  exact ⟨late, (recurrence_iff compare).mp hits⟩

end OMA.R_oeis_a305400_R1_H1_R1
