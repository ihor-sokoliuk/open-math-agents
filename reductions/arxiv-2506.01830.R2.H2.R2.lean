import OMAReductions.R_arxiv_2506_01830_R2

/-!
# Escaping divisor-sum orbits must generate unbounded record primes

The key estimate bounds exponents k for which p^k - 1 has all prime factors
in a prescribed finite interval. We then split record producers by the sign
of a power of p modulo the new record prime.
-/

namespace OMA.R_arxiv_2506_01830_R2_H2_R2

open Finset Filter

/-- Bound records contributed by an odd-length geometric sum. -/
def H1 : Prop :=
  ∀ u : ℕ → ℕ, (∀ j, Odd (u j)) → (∀ j, 1 < u j) →
    (∀ j, u (j+1) = ordCompl[2] (ArithmeticFunction.sigma 1 (u j))) →
    (∀ k : ℕ, (∏ j ∈ Finset.range k, ((u j).minFac-2)*(ordProj[2] (ArithmeticFunction.sigma 1 (u j)))^2) ≤
      (∏ j ∈ Finset.range k, (2*(u j).primeFactors.card+((u j).minFac-2)))) →
    ∃ B : ℕ, ∀ j q : ℕ, q ∈ (u (j+1)).primeFactors →
      (∀ i ≤ j, ∀ r ∈ (u i).primeFactors, r < q) →
      ∀ p ∈ (u j).primeFactors, ∀ d : ℕ, 3 ≤ d → Odd d →
      d ∣ (u j).factorization p + 1 → q ∣ (∑ i ∈ range d, p ^ i) → q ≤ B

/-- Bound records contributed by a half-length factor p^d + 1. -/
def H2 : Prop :=
  ∀ u : ℕ → ℕ, (∀ j, Odd (u j)) → (∀ j, 1 < u j) →
    (∀ j, u (j+1) = ordCompl[2] (ArithmeticFunction.sigma 1 (u j))) →
    (∀ k : ℕ, (∏ j ∈ Finset.range k, ((u j).minFac-2)*(ordProj[2] (ArithmeticFunction.sigma 1 (u j)))^2) ≤
      (∏ j ∈ Finset.range k, (2*(u j).primeFactors.card+((u j).minFac-2)))) →
    ∃ B : ℕ, ∀ j q : ℕ, q ∈ (u (j+1)).primeFactors →
      (∀ i ≤ j, ∀ r ∈ (u i).primeFactors, r < q) →
      ∀ p ∈ (u j).primeFactors, ∀ d : ℕ, 2 ≤ d →
      2 * d ∣ (u j).factorization p + 1 → q ∣ p ^ d + 1 → q ≤ B

theorem valuation_control (p q : ℕ) (hp : 1 < p) :
    ∃ A : ℕ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      (p ^ k - 1).factorization q ≤ (A * k).factorization q := by
  by_cases hq : q.Prime
  · let : Fact q.Prime := ⟨hq⟩
    by_cases hex : ∃ a : ℕ, 0 < a ∧ q ∣ p ^ a - 1
    · obtain ⟨a, ha, hd⟩ := hex
      let x := p ^ a
      have hx : 1 < x := one_lt_pow₀ hp ha.ne'
      have hdx : q ∣ x - 1 := hd
      have hnx : ¬ q ∣ x := by
        intro h
        have h1 := Nat.dvd_sub h hdx
        rw [show x - (x - 1) = 1 by omega] at h1
        exact hq.not_dvd_one h1
      have hx1 : 0 < x - 1 := by omega
      refine ⟨(x + 1) * (x - 1) * 2, by positivity, ?_⟩
      intro k hk
      have hdvd : p ^ k - 1 ∣ x ^ (2 * k) - 1 := by
        unfold x
        rw [← pow_mul]
        exact Nat.pow_sub_one_dvd_pow_sub_one p (by exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
      have hne : x ^ (2 * k) - 1 ≠ 0 :=
        Nat.sub_ne_zero_of_lt (one_lt_pow₀ hx (by positivity))
      have hpk : p ^ k - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hp hk.ne')
      refine ((Nat.factorization_le_iff_dvd hpk hne).mpr hdvd q).trans ?_
      have hxm : x - 1 ≠ 0 := by omega
      rw [mul_assoc _ 2 k, Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) hxm]
      simp only [Finsupp.add_apply, Nat.factorization_def _ hq]
      by_cases h2 : q = 2
      · subst q
        have h := padicValNat.pow_two_sub_one hx hnx (by positivity : 2 * k ≠ 0)
          (show Even (2 * k) from ⟨k, by omega⟩)
        omega
      · have h := padicValNat.pow_sub_pow (hq.odd_of_ne_two h2) hx hdx hnx
          (by positivity : 2 * k ≠ 0)
        rw [one_pow] at h
        omega
    · refine ⟨1, by decide, ?_⟩
      intro k hk
      rw [Nat.factorization_eq_zero_of_not_dvd (show ¬ q ∣ p ^ k - 1 from
        fun hd ↦ hex ⟨k, hk, hd⟩)]
      exact Nat.zero_le _
  · exact ⟨1, by decide, fun k _ ↦ by simp [Nat.factorization_eq_zero_of_not_prime _ hq]⟩

theorem smooth_exponents (p B : ℕ) (hp : 1 < p) :
    ∃ M : ℕ, ∀ k : ℕ, 0 < k → (∀ q ∈ (p ^ k - 1).primeFactors, q ≤ B) → k ≤ M := by
  choose A ha hv using fun q ↦ valuation_control p q hp
  let C := ∏ q ∈ range (B + 1), A q
  have hc : 0 < C := prod_pos fun q _ ↦ ha q
  refine ⟨C + 4, ?_⟩
  intro k hk hs
  have hn : p ^ k - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hp hk.ne')
  have hd : p ^ k - 1 ∣ C * k := by
    apply (Nat.factorization_le_iff_dvd hn (by positivity)).mp
    intro q
    by_cases hq : q.Prime
    · by_cases hdiv : q ∣ p ^ k - 1
      · have hB := hs q (Nat.mem_primeFactors.mpr ⟨hq, hdiv, hn⟩)
        have hAC : A q ∣ C := dvd_prod_of_mem A (mem_range.mpr (by omega))
        exact (hv q k hk).trans ((Nat.factorization_le_iff_dvd
          (Nat.mul_pos (ha q) hk).ne' (Nat.mul_pos hc hk).ne').mpr
          (mul_dvd_mul_right hAC k) q)
      · rw [Nat.factorization_eq_zero_of_not_dvd hdiv]
        exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  have hle := Nat.le_of_dvd (Nat.mul_pos hc hk) hd
  by_contra! h
  have h4 : 4 ≤ k := by omega
  have hg : k ^ 2 ≤ 2 ^ k := by
    clear * - h4
    induction k, h4 using Nat.le_induction with
    | base => decide
    | succ k h4 ih =>
      rw [pow_succ 2]
      nlinarith
  have hp2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp k
  have hC := Nat.mul_le_mul_right k (show C + 2 ≤ k by omega)
  have hpk : k ^ 2 ≤ C * k + 1 := by omega
  nlinarith

theorem pow_diff (p k : ℕ) (hp : 1 < p) :
    p ^ k - 1 = (p - 1) * ∑ i ∈ range k, p ^ i := by
  rw [Nat.geomSum_eq hp, Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one p k)]

theorem geom_dvd_sigma {p n : ℕ} (hn : 0 < n) (hp : p ∈ n.primeFactors) :
    (∑ i ∈ range (n.factorization p + 1), p ^ i) ∣ ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hn.ne']
  exact dvd_prod_of_mem (fun r ↦ ∑ i ∈ range (n.factorization r + 1), r ^ i) hp

/-- Finitely many n have both n and the odd part of sigma(n) supported below B. -/
theorem smooth_neighbors (B : ℕ) (hB : 2 ≤ B) :
    ∃ N : ℕ, ∀ n : ℕ, 0 < n → (∀ p ∈ n.primeFactors, p ≤ B) →
      (∀ q ∈ (ordCompl[2] (ArithmeticFunction.sigma 1 n)).primeFactors, q ≤ B) →
      n ≤ N := by
  choose M hM using fun p : ℕ ↦ smooth_exponents (max 2 p) B (by omega)
  refine ⟨∏ p ∈ range (B+1), (p+1) ^ M p, ?_⟩
  intro n hn hnB hsB
  have hspos : ArithmeticFunction.sigma 1 n ≠ 0 := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact ne_of_gt (sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩)
  have hexp (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p + 1 ≤ M p := by
    have hp2 := (Nat.mem_primeFactors.mp hp).1.two_le
    apply hM p _ (by omega)
    rw [max_eq_right hp2]
    intro q hq
    obtain ⟨hqpr, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    rw [pow_diff p _ hp2] at hqd
    rcases hqpr.dvd_mul.mp hqd with hq1 | hq2
    · have := Nat.le_of_dvd (by omega : 0 < p - 1) hq1
      have := hnB p hp
      omega
    have hqs := hq2.trans (geom_dvd_sigma hn hp)
    rw [← Nat.ordProj_mul_ordCompl_eq_self (ArithmeticFunction.sigma 1 n) 2] at hqs
    rcases hqpr.dvd_mul.mp hqs with h2 | ho
    · exact (Nat.le_of_dvd (by decide : 0 < 2) (hqpr.dvd_of_dvd_pow h2)).trans hB
    · exact hsB q (Nat.mem_primeFactors.mpr ⟨hqpr, ho, (Nat.ordCompl_pos 2 hspos).ne'⟩)
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hn.ne'
    _ ≤ ∏ p ∈ n.primeFactors, (p+1) ^ M p := by
      apply prod_le_prod'
      intro p hp
      exact (Nat.pow_le_pow_left (Nat.le_succ p) _).trans
        (Nat.pow_le_pow_right (by omega) (by have := hexp p hp; omega))
    _ ≤ _ := by
      apply prod_le_prod_of_subset_of_one_le'
      · intro p hp
        exact mem_range.mpr (Nat.lt_succ_of_le (hnB p hp))
      · intro p _ _
        exact Nat.pow_pos (Nat.succ_pos p)

theorem split_factor {p q : ℕ} (hp : 1 < p) (hq : q.Prime)
    (hgap : p + 1 < q) (k : ℕ) (hk : 0 < k) (hd : q ∣ p ^ k - 1) :
    (∃ d : ℕ, 3 ≤ d ∧ Odd d ∧ d ∣ k ∧ q ∣ (∑ i ∈ range d, p ^ i)) ∨
    (∃ d : ℕ, 2 ≤ d ∧ 2 * d ∣ k ∧ q ∣ p ^ d + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨t, rfl⟩ := he
      have ht : 0 < t := by omega
      have ht1 : 1 ≤ p ^ t := Nat.pow_pos (by omega)
      have hfac : p ^ (t+t) - 1 = (p ^ t - 1) * (p ^ t + 1) := by
        rw [pow_add, Nat.sub_mul, one_mul, mul_add, mul_one]
        omega
      rw [hfac] at hd
      rcases hq.dvd_mul.mp hd with hminus | hplus
      · rcases ih t (by omega) ht hminus with ⟨d, ha, hb, hc, hd⟩ | ⟨d, ha, hb, hc⟩
        · exact Or.inl ⟨d, ha, hb, dvd_add hc hc, hd⟩
        · exact Or.inr ⟨d, ha, dvd_add hb hb, hc⟩
      · have ht2 : 2 ≤ t := by
          by_contra! h
          rw [show t = 1 by omega, pow_one] at hplus
          exact hgap.not_ge (Nat.le_of_dvd (by omega) hplus)
        exact Or.inr ⟨t, ht2, by rw [two_mul], hplus⟩
    · have hn : ¬ q ∣ p - 1 := fun h ↦ by
        have := Nat.le_of_dvd (by omega : 0 < p - 1) h
        omega
      have hk1 : k ≠ 1 := by
        intro h
        rw [h, pow_one] at hd
        exact hn hd
      rw [pow_diff p k hp] at hd
      have hk3 : 3 ≤ k := by obtain ⟨t, ht⟩ := ho; omega
      exact Or.inl ⟨k, hk3, ho, dvd_rfl, (hq.dvd_mul.mp hd).resolve_left hn⟩

theorem record_source (n q : ℕ) (ho : Odd n) (hn : 0 < n)
    (hq : q ∈ (ordCompl[2] (ArithmeticFunction.sigma 1 n)).primeFactors)
    (hrec : ∀ r ∈ n.primeFactors, r < q) :
    ∃ p ∈ n.primeFactors, p + 1 < q ∧ q ∣ p ^ (n.factorization p + 1) - 1 := by
  obtain ⟨hqpr, hdiv, _⟩ := Nat.mem_primeFactors.mp hq
  have hd := hdiv.trans (Nat.ordCompl_dvd (ArithmeticFunction.sigma 1 n) 2)
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hn.ne'] at hd
  obtain ⟨p, hp, hpd⟩ := hqpr.prime.exists_mem_finset_dvd hd
  have hlt := hrec p hp
  obtain ⟨hppr, hpn, _⟩ := Nat.mem_primeFactors.mp hp
  have hpodd := hppr.odd_of_ne_two (fun h ↦ ho.not_two_dvd_nat (h ▸ hpn))
  have hqodd := hqpr.odd_of_ne_two (by have := hppr.two_le; omega)
  have hgap : p + 1 < q := by
    obtain ⟨a, ha⟩ := hpodd
    obtain ⟨b, hb⟩ := hqodd
    omega
  refine ⟨p, hp, hgap, ?_⟩
  rw [pow_diff p _ hppr.one_lt]
  exact dvd_mul_of_dvd_right hpd _

theorem main : H1 → H2 → OMA.R_arxiv_2506_01830_R2.H2 := by
  intro h1 h2 u ho hn step hprod hesc
  obtain ⟨A, ha⟩ := h1 u ho hn step hprod
  obtain ⟨C, hc⟩ := h2 u ho hn step hprod
  let B := A + C + u 0 + 2
  have hb : ∀ j : ℕ, ∀ q ∈ (u j).primeFactors, q ≤ B := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro q hq
      cases j with
      | zero =>
        have ht := Nat.le_of_dvd (show 0 < u 0 by have := hn 0; omega)
          (Nat.mem_primeFactors.mp hq).2.1
        unfold B
        omega
      | succ j =>
        by_contra! hqB
        have hr : ∀ i ≤ j, ∀ r ∈ (u i).primeFactors, r < q :=
          fun i hi r h ↦ (ih i (by omega) r h).trans_lt hqB
        obtain ⟨p, hp, hg, hd⟩ := record_source (u j) q (ho j) (by have := hn j; omega)
          (by rw [← step j]; exact hq) (hr j le_rfl)
        have hp1 := (Nat.mem_primeFactors.mp hp).1.one_lt
        have hqpr := (Nat.mem_primeFactors.mp hq).1
        rcases split_factor hp1 hqpr hg _ (Nat.succ_pos _) hd with
          ⟨d, hd3, hdodd, hdk, hqd⟩ | ⟨d, hd2, hdk, hqd⟩
        · have := ha j q hq hr p hp d hd3 hdodd hdk hqd
          unfold B at hqB
          omega
        · have := hc j q hq hr p hp d hd2 hdk hqd
          unfold B at hqB
          omega
  obtain ⟨N, hN⟩ := smooth_neighbors B (by unfold B; omega)
  obtain ⟨j, hj⟩ := (hesc.eventually (eventually_gt_atTop N)).exists
  exact hj.not_ge (hN (u j) (by have := hn j; omega) (hb j)
    (by rw [← step j]; exact hb (j+1)))

end OMA.R_arxiv_2506_01830_R2_H2_R2

