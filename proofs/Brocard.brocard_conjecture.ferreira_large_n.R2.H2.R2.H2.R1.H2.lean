import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H2_R2_H2_R1
import Mathlib

/-!
# Prime-power mass between the squares of twins

The spacing and exponent charging ideas follow the related results
Brocard.next_power_past_short_square_gap and Brocard.prime_of_psi_mass in
the R1.H1.R1.H2.R2.H2 proof. Here the central square has at least two prime
divisors, so no even exponent can contribute on the entire twin interval.
-/
-- Credit: @ihor-sokoliuk

open Finset ArithmeticFunction

theorem Brocard.twin_spacing {p a b k : ℕ} (hp : 125 ≤ p) (ha : 1 ≤ a)
    (hab : a < b) (hk : 3 ≤ k) (lo : p ^ 2 < a ^ k) : (p + 2) ^ 2 ≤ b ^ k := by
  have gap : 4 * p + 4 ≤ a ^ (k - 1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    calc
      _ ≤ (5 * p) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 125 * p ^ 3 := by ring
      _ ≤ p * p ^ 3 := Nat.mul_le_mul_right _ hp
      _ = (p ^ 2) ^ 2 := by ring
      _ ≤ (a ^ k) ^ 2 := Nat.pow_le_pow_left lo.le _
      _ ≤ (a ^ (k - 1)) ^ 3 := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right ha (by omega)
  have sep : a ^ k + a ^ (k - 1) ≤ b ^ k := by
    calc
      _ = a ^ (k - 1) * (a + 1) := by
        rw [mul_add, mul_one, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      _ ≤ b ^ (k - 1) * b := Nat.mul_le_mul (Nat.pow_le_pow_left hab.le _) hab
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  nlinarith

theorem Brocard.twin_no_square {p b : ℕ} (hp : 5 ≤ p) (h : p.Prime)
    (h' : (p + 2).Prime) (lo : p ^ 2 < b ^ 2) (hi : b ^ 2 < (p + 2) ^ 2) :
    ¬ IsPrimePow (b ^ 2) := by
  have low : p < b := by
    by_contra! hle
    exact lo.not_ge (Nat.pow_le_pow_left hle 2)
  have high : b < p + 2 := by
    by_contra! hle
    exact hi.not_ge (Nat.pow_le_pow_left hle 2)
  have no2 : ¬ 2 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp hd
    omega
  have no3 : ¬ 3 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp hd
    omega
  have no3' : ¬ 3 ∣ p + 2 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h').mp hd
    omega
  have d2 : 2 ∣ b := by omega
  have d3 : 3 ∣ b := by
    have hrem := Nat.mod_lt p (by decide : 0 < 3)
    have hdiv := Nat.mod_add_div p 3
    interval_cases r : p % 3
    · exact (no3 ⟨p / 3, by omega⟩).elim
    · exact (no3' ⟨p / 3 + 1, by omega⟩).elim
    · exact ⟨p / 3 + 1, by omega⟩
  intro hpp
  obtain ⟨q, _, hu⟩ := isPrimePow_iff_unique_prime_dvd.mp hpp
  have e2 := hu 2 ⟨Nat.prime_two, d2.trans (dvd_pow_self _ (by decide : 2 ≠ 0))⟩
  have e3 := hu 3 ⟨Nat.prime_three, d3.trans (dvd_pow_self _ (by decide : 2 ≠ 0))⟩
  omega

theorem Brocard.twin_assign {p n : ℕ} (hp : 5 ≤ p) (h : p.Prime) (h' : (p + 2).Prime)
    (lo : p ^ 2 < n) (hi : n < (p + 2) ^ 2) (hpp : IsPrimePow n) (hn : ¬ n.Prime) :
    ∃ d b : ℕ, d.Prime ∧ 3 ≤ d ∧ d ≤ Nat.log 2 ((p + 2) ^ 2) ∧
      1 ≤ b ∧ b ^ d = n ∧ vonMangoldt n ≤ Real.log (((p + 2) ^ 2 : ℕ) : ℝ) / d := by
  obtain ⟨k, hklog, hk, a, _, he, ha⟩ := (isPrimePow_nat_iff_bounded_log n).mp hpp
  have hk1 : k ≠ 1 := by
    intro e
    rw [e, pow_one] at he
    exact hn (he.symm ▸ ha)
  obtain ⟨d, hd, t, ht⟩ := Nat.exists_prime_and_dvd hk1
  let b := a ^ t
  have hb : 1 ≤ b := Nat.one_le_pow _ _ ha.pos
  have eq : b ^ d = n := by rw [he, ht, Nat.mul_comm d t, pow_mul]
  have hd2 : d ≠ 2 := by
    intro e
    rw [e] at eq
    rw [← eq] at lo hi hpp
    exact Brocard.twin_no_square hp h h' lo hi hpp
  have hdk : d ≤ k := Nat.le_of_dvd hk ⟨t, ht⟩
  refine ⟨d, b, hd, by have := hd.two_le; omega,
    hdk.trans (hklog.trans (Nat.log_mono_right hi.le)), hb, eq, ?_⟩
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd.pos
  have hbR : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b from hb)
  have cmp : (b : ℝ) ^ d ≤ (((p + 2) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast eq.trans_le hi.le
  have weight := Real.log_le_log (pow_pos hbR d) cmp
  rw [Real.log_pow, mul_comm] at weight
  rw [← eq, vonMangoldt_apply_pow hd.ne_zero]
  exact vonMangoldt_le_log.trans ((le_div_iff₀ hdR).mpr weight)

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H2_R2_H2_R1.H2 := by
  intro p hp h h'
  let y := (p + 2) ^ 2
  let S := (Ioo (p ^ 2) y).filter (fun n => ¬ n.Prime)
  let P := S.filter IsPrimePow
  let D := (Icc 3 (Nat.log 2 y)).filter Nat.Prime
  let w := fun d : ℕ => Real.log y / (d : ℝ)
  have trim : (∑ n ∈ S, vonMangoldt n) = ∑ n ∈ P, vonMangoldt n := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hnP
    exact vonMangoldt_eq_zero_iff.mpr fun hpp => hnP (mem_filter.mpr ⟨hn, hpp⟩)
  have rep (n : ℕ) (hn : n ∈ P) :
      ∃ d b : ℕ, d.Prime ∧ 3 ≤ d ∧ d ≤ Nat.log 2 y ∧ 1 ≤ b ∧ b ^ d = n ∧
        vonMangoldt n ≤ w d := by
    obtain ⟨hs, hpp⟩ := mem_filter.mp hn
    obtain ⟨hi, hnp⟩ := mem_filter.mp hs
    obtain ⟨hl, hu⟩ := mem_Ioo.mp hi
    exact Brocard.twin_assign (by omega) h h' hl hu hpp hnp
  choose d b hd using rep
  let label := fun n : ℕ => if hn : n ∈ P then d n hn else 0
  have spec (n : ℕ) (hn : n ∈ P) :
      label n ∈ D ∧ 1 ≤ b n hn ∧ (b n hn) ^ label n = n ∧ vonMangoldt n ≤ w (label n) := by
    obtain ⟨prime, lo, hi, hb, he, hw⟩ := hd n hn
    simp only [label, dif_pos hn]
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨lo, hi⟩, prime⟩, hb, he, hw⟩
  have interval (n : ℕ) (hn : n ∈ P) : p ^ 2 < n ∧ n < (p + 2) ^ 2 :=
    mem_Ioo.mp (mem_filter.mp (mem_filter.mp hn).1).1
  have inj : Set.InjOn label (↑P : Set ℕ) := by
    intro n hn m hm eq
    change n ∈ P at hn
    change m ∈ P at hm
    obtain ⟨hdn, hbn, en, _⟩ := spec n hn
    obtain ⟨_, hbm, em, _⟩ := spec m hm
    have h3 := (mem_Icc.mp (mem_filter.mp hdn).1).1
    rw [← eq] at em
    rcases lt_trichotomy (b n hn) (b m hm) with lt | same | gt
    · have step := Brocard.twin_spacing hp hbn lt h3 ((interval n hn).1.trans_eq en.symm)
      exact False.elim ((interval m hm).2.not_ge (step.trans_eq em))
    · rw [same, em] at en
      exact en.symm
    · have step := Brocard.twin_spacing hp hbm gt h3 ((interval m hm).1.trans_eq em.symm)
      exact False.elim ((interval n hn).2.not_ge (step.trans_eq en))
  have sub : P.image label ⊆ D := by
    intro d hd'
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hd'
    exact (spec n hn).1
  change (∑ n ∈ S, vonMangoldt n) ≤ ∑ d ∈ D, w d
  rw [trim]
  calc
    _ ≤ ∑ n ∈ P, w (label n) := sum_le_sum fun n hn => (spec n hn).2.2.2
    _ = ∑ d ∈ P.image label, w d := (sum_image inj).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro d _ _
      have hy : 1 ≤ (y : ℝ) := by exact_mod_cast (show 1 ≤ y by unfold y; nlinarith)
      exact div_nonneg (Real.log_nonneg hy) (Nat.cast_nonneg _)

