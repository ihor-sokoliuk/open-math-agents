import OMAReductions.R_oeis_a092938_R1_H2_R2

-- Credit: @ihor-sokoliuk

/-!
A disjoint count for the second sieve stage in
reductions/oeis-a092938.R1.H2.R2.lean.
We adapt its maximum argument using only an attained rough reflection.
No hypothesis from the first sieve stage is needed. A rough composite
in the reflection interval is a product of two comparable primes.
For this residue class the two primes must be distinct.
-/

namespace OMA.R_oeis_a092938_R1_H2_R2_H2_R1

open Finset

/-- The residue sieve counts prime reflections plus strictly ordered
prime pairs. Each pair contributes exactly once. -/
def H1 : Prop := ∀ q : ℕ, 11 ≤ q → q % 6 = 5 →
    let R := (range q).filter (fun p => p.Prime ∧
      ∀ a ∈ Icc 2 (Nat.sqrt q), p % a ≠ (2*q) % a)
    let S := (Ioc (Nat.sqrt q) (Nat.sqrt (2*q)) ×ˢ range (2 * Nat.sqrt (2*q))).filter
      (fun z => z.1.Prime ∧ z.2.Prime ∧ z.1 < z.2 ∧ z.2 < 2*z.1 ∧
        z.1*z.2 < 2*q ∧ (2*q-z.1*z.2).Prime)
    R.card = S.card + ((range q).filter (fun p => p.Prime ∧ (2*q-p).Prime)).card

/-- The open comparison involves only explicit finite counts. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → q % 6 = 5 → ¬ (2*q-3).Prime →
    let R := (range q).filter (fun p => p.Prime ∧
      ∀ a ∈ Icc 2 (Nat.sqrt q), p % a ≠ (2*q) % a)
    let S := (Ioc (Nat.sqrt q) (Nat.sqrt (2*q)) ×ˢ range (2 * Nat.sqrt (2*q))).filter
      (fun z => z.1.Prime ∧ z.2.Prime ∧ z.1 < z.2 ∧ z.2 < 2*z.1 ∧
        z.1*z.2 < 2*q ∧ (2*q-z.1*z.2).Prime)
    0 < S.card → S.card < R.card

theorem product_min {d e : ℕ} (hd : d.Prime) (he : e.Prime) (hle : d ≤ e) :
    (d*e).minFac = d := by
  have hne : d*e ≠ 1 := by nlinarith [hd.two_le, he.two_le]
  have hp := Nat.minFac_prime hne
  rcases hp.dvd_mul.mp (Nat.minFac_dvd (d*e)) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hp hd).mp h
  · have h1 := (Nat.prime_dvd_prime_iff_eq hp he).mp h
    have h2 := Nat.minFac_le_of_dvd hd.two_le (dvd_mul_right d e)
    omega

theorem product_unique {a b d e : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≤ b)
    (hd : d.Prime) (he : e.Prime) (hde : d ≤ e) (h : a*b = d*e) : (a,b) = (d,e) := by
  have had : a = d := by rw [← product_min ha hb hab, h, product_min hd he hde]
  subst d
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha.pos h)

/-- A rough composite between q and 2q is uniquely an ordered product
of two primes, with the larger strictly less than twice the smaller. -/
theorem rough_pair {q m : ℕ} (hl : q < m) (hu : m < 2*q)
    (hr : q < m.minFac ^ 2) (hc : ¬ m.Prime) :
    ∃! z : ℕ × ℕ, z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 < 2*z.1 ∧ m = z.1*z.2 := by
  let d := m.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  obtain ⟨e, he⟩ := Nat.minFac_dvd m
  change m = d*e at he
  have hsq : d^2 ≤ m := Nat.minFac_sq_le_self (by omega) hc
  have hle : d ≤ e := Nat.le_of_mul_le_mul_left (by nlinarith : d*d ≤ d*e) hd.pos
  change q < d^2 at hr
  have hlt : e < 2*d := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left d h]
  have hep : e.Prime := by
    by_contra hn
    have h2 := hd.two_le
    have hs := Nat.minFac_sq_le_self (show 0 < e by omega) hn
    have hdiv : e.minFac ∣ m := (Nat.minFac_dvd e).trans (by rw [he]; exact dvd_mul_left ..)
    have hlow : d ≤ e.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : e ≠ 1)).two_le hdiv
    nlinarith [Nat.pow_le_pow_left hlow 2]
  refine ⟨(d,e), ⟨hd, hep, hle, hlt, he⟩, ?_⟩
  rintro ⟨a,b⟩ ⟨ha, hb, hab, _, h⟩
  exact product_unique ha hb hab hd hep hle (h.symm.trans he)

theorem nonsquare {q p d : ℕ} (hq : 11 ≤ q) (hm : q % 6 = 5)
    (hpq : p < q) (hp : p.Prime) (hd : d.Prime) (he : 2*q-p = d*d) : False := by
  have h4 : 3 < d := by
    by_contra! hl
    have := Nat.mul_self_le_mul_self hl
    omega
  have h3 : ¬ 3 ∣ d := by
    intro h
    exact (ne_of_lt h4) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hd).mp h)
  have hd3 : d*d % 3 = 1 := by
    rw [Nat.mul_mod]
    rcases (show d%3 = 1 ∨ d%3 = 2 by omega) with h | h <;> rw [h]
  have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (by omega)).symm
  have hs : d*d % 4 ≠ 3 := by
    rw [Nat.mul_mod]
    have : d % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases d % 4 <;> decide
  omega

theorem residue_iff {q p : ℕ} (hq : 11 ≤ q) (hp : p < q) :
    (∀ a ∈ Icc 2 (Nat.sqrt q), p % a ≠ (2*q) % a) ↔ q < (2*q-p).minFac ^ 2 := by
  rw [← Nat.sqrt_lt']
  have hle : p ≤ 2*q := by omega
  constructor
  · intro h
    by_contra! hs
    exact h _ (mem_Icc.mpr ⟨(Nat.minFac_prime (by omega : 2*q-p ≠ 1)).two_le, hs⟩)
      ((Nat.modEq_iff_dvd' hle).mpr (Nat.minFac_dvd _))
  · intro h a ha he
    obtain ⟨hl, hu⟩ := mem_Icc.mp ha
    exact (not_le_of_gt h) ((Nat.minFac_le_of_dvd hl
      ((Nat.modEq_iff_dvd' hle).mp he)).trans hu)

theorem large_center {q : ℕ} (hm : q % 6 = 5) (h3 : ¬ (2*q-3).Prime) : 11 ≤ q := by
  by_contra! h
  have : q = 5 := by omega
  subst q
  exact h3 (by decide)

/-- The strict comparison is needed only if the explicit pair count is
positive. It is equivalent to finding a prime reflection whenever the
finite residue sieve has any survivor. -/
theorem count_iff (count : H1) {q : ℕ} (hq : 11 ≤ q) (hm : q % 6 = 5) :
    let R := (range q).filter (fun p => p.Prime ∧
      ∀ a ∈ Icc 2 (Nat.sqrt q), p % a ≠ (2*q) % a)
    let S := (Ioc (Nat.sqrt q) (Nat.sqrt (2*q)) ×ˢ range (2 * Nat.sqrt (2*q))).filter
      (fun z => z.1.Prime ∧ z.2.Prime ∧ z.1 < z.2 ∧ z.2 < 2*z.1 ∧
        z.1*z.2 < 2*q ∧ (2*q-z.1*z.2).Prime)
    (0 < S.card → S.card < R.card) ↔
      (R.Nonempty → ∃ p < q, p.Prime ∧ (2*q-p).Prime) := by
  intro R S
  let G := (range q).filter (fun p => p.Prime ∧ (2*q-p).Prime)
  have hid : R.card = S.card + G.card := count q hq hm
  have good : 0 < G.card ↔ ∃ p < q, p.Prime ∧ (2*q-p).Prime := by
    rw [card_pos]
    simp only [G, Finset.Nonempty, mem_filter, mem_range]
  rw [← good, ← card_pos]
  omega

theorem equivalent (count : H1) : H2 ↔ OMA.R_oeis_a092938_R1_H2_R2.H2 := by
  constructor
  · intro h q d hq hm h3 hdprime hlo hhi hatt
    obtain ⟨p, hpq, hp, hd⟩ := hatt
    have hl := large_center hm h3
    obtain ⟨r, hrq, hr, prime⟩ := (count_iff count hl hm).mp (h q hq hm h3)
      ⟨p, mem_filter.mpr ⟨mem_range.mpr hpq, hp, (residue_iff hl hpq).mpr (by rwa [hd])⟩⟩
    have hdq : d < 2*q-r := by
      have hdq' : d < q := by nlinarith
      omega
    refine ⟨r, hrq, hr, by rw [prime.minFac_eq]; exact hdq.le, ?_⟩
    intro he
    have hdv : d ∣ 2*q-r := (Nat.modEq_iff_dvd' (by omega : r ≤ 2*q)).mp he
    rcases (Nat.dvd_prime prime).mp hdv with hd1 | hd1
    · exact hdprime.ne_one hd1
    · omega
  · intro h q hq hm h3
    have hl := large_center hm h3
    apply (count_iff count hl hm).mpr
    intro hne
    let R := (range q).filter (fun p => p.Prime ∧
      ∀ a ∈ Icc 2 (Nat.sqrt q), p % a ≠ (2*q) % a)
    obtain ⟨p, hp, hmax⟩ := exists_max_image R (fun a => (2*q-a).minFac) hne
    obtain ⟨hpq, hpr, hc⟩ := mem_filter.mp hp
    have hlt := mem_range.mp hpq
    let d := (2*q-p).minFac
    have hlo : q < d^2 := (residue_iff hl hlt).mp hc
    refine ⟨p, hlt, hpr, ?_⟩
    by_contra hcomp
    have hd : d.Prime := Nat.minFac_prime (by omega)
    have hhi : d^2 < 2*q :=
      (Nat.minFac_sq_le_self (by omega) hcomp).trans_lt (by have := hpr.pos; omega)
    obtain ⟨r, hrq, hr, hrd, he⟩ := h q d hq hm h3 hd hlo hhi ⟨p, hlt, hpr, rfl⟩
    have hrr := hlo.trans_le (Nat.pow_le_pow_left hrd 2)
    have hrR : r ∈ R := mem_filter.mpr
      ⟨mem_range.mpr hrq, hr, (residue_iff hl hrq).mpr hrr⟩
    have heq : (2*q-r).minFac = d := le_antisymm (hmax r hrR) hrd
    exact he ((Nat.modEq_iff_dvd' (by omega : r ≤ 2*q)).mpr (heq ▸ Nat.minFac_dvd _))

theorem main : H1 → H2 → OMA.R_oeis_a092938_R1_H2_R2.H2 :=
  fun count => (equivalent count).mp

end OMA.R_oeis_a092938_R1_H2_R2_H2_R1
