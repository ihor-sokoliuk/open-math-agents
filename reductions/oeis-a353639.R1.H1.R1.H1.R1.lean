import OMAReductions.R_oeis_a353639_R1_H1_R1
import Mathlib

/-!
# The exponent-one Euler prime determined by the square

For a fixed odd s the only possible special prime is 2u−1, where u is
s² divided by gcd(s²,σ(s²)). The gcd must equal the deficiency. Every
coprime split of s forces one of the two divisor sums into the gcd, and
the least prime factor supplies a lower bound on it.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_oeis_a353639_R1_H1_R1_H1_R1

open ArithmeticFunction Finset

/-- The remaining obstruction involves only the odd square root.
In the indicated range the unique candidate must fail primality or divide s. -/
def H1 : Prop := ∀ s : ℕ, Odd s → 1 < s →
  let N := s ^ 2
  let D := Nat.gcd N (sigma 1 N)
  let u := N / D
  sigma 1 N + D = 2 * N →
  s.minFac ^ 2 + s.minFac + 1 ≤ D →
  (∀ x y : ℕ, s = x * y → Nat.Coprime x y →
    sigma 1 (x ^ 2) ∣ D ∨ sigma 1 (y ^ 2) ∣ D) →
  (2 * u - 1).Prime → 2 * u - 1 ∣ s

/-- The deficiency test forces a nontrivial coprime split even before
testing primality of the normalized numerator. -/
def H2 : Prop := ∀ s : ℕ, Odd s → 1 < s →
  sigma 1 (s ^ 2) + Nat.gcd (s ^ 2) (sigma 1 (s ^ 2)) = 2 * s ^ 2 →
  ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ s = x * y ∧ Nat.Coprime x y

/-- The multiplicativity equation for the exponent-one branch. -/
theorem perfect_eq {p s : ℕ} (hp : p.Prime) (hs : Odd s) (hps : ¬ p ∣ s) :
    (p * s ^ 2).Perfect ↔ (p + 1) * sigma 1 (s ^ 2) = 2 * (p * s ^ 2) := by
  have hcop := (hp.coprime_iff_not_dvd.mpr hps).pow_right 2
  have hσ : sigma 1 p = p + 1 := by
    simpa [sum_range_succ, add_comm] using (sigma_one_apply_prime_pow (i := 1) hp)
  have hn : 0 < p * s ^ 2 := Nat.mul_pos hp.pos (pow_pos hs.pos _)
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hn, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime hcop, hσ]

/-- The common factor is exactly the deficiency, and the reduced denominator
determines p. In particular the quotient is odd. -/
theorem normalize {p s : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hs : Odd s)
    (hps : ¬ p ∣ s) (hperf : (p * s ^ 2).Perfect) :
    let N := s ^ 2
    let S := sigma 1 N
    let D := Nat.gcd N S
    let u := N / D
    D = 2 * N - S ∧ S + D = 2 * N ∧ N = D * u ∧ S = D * p ∧
      p = 2 * u - 1 ∧ Odd u ∧ (∀ q : ℕ, q.Prime → q ∣ p + 1 → q = 2 ∨ q ∣ s) := by
  let N := s ^ 2
  let S := sigma 1 N
  let d := 2 * N - S
  let v := (p + 1) / 2
  have hv : p + 1 = 2 * v := by unfold v; omega
  have he : (p + 1) * S = 2 * (p * N) := (perfect_eq hp hs hps).mp hperf
  have hsle : S ≤ 2 * N := by
    by_contra! h
    nlinarith
  have hd : S + d = 2 * N := by unfold d; omega
  have ed : S = d * p := by nlinarith [congrArg (fun z => z * p) hd]
  have en : N = d * v := by
    have heq : 2 * N = d * (p + 1) := by rw [← hd, ed]; ring
    rw [hv] at heq
    nlinarith
  have gcd : Nat.gcd N S = d := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left N S) 2) (Nat.gcd_dvd_right N S)
    · exact Nat.dvd_gcd ⟨v, en⟩ ⟨p, ed⟩
  have hdpos : 0 < d := gcd ▸ Nat.gcd_pos_of_pos_left S (pow_pos hs.pos 2)
  have eu : N / Nat.gcd N S = v := by
    rw [gcd, en, Nat.mul_div_cancel_left _ hdpos]
  have hvn : v ∣ N := ⟨d, en.trans (Nat.mul_comm _ _)⟩
  change Nat.gcd N S = d ∧ S + Nat.gcd N S = 2 * N ∧
    N = Nat.gcd N S * (N / Nat.gcd N S) ∧ S = Nat.gcd N S * p ∧
    p = 2 * (N / Nat.gcd N S) - 1 ∧ Odd (N / Nat.gcd N S) ∧ _
  rw [eu, gcd]
  refine ⟨rfl, hd, en, ed, by omega, (show Odd (s ^ 2) from hs.pow).of_dvd_nat hvn, ?_⟩
  intro q hq hq1
  rw [hv] at hq1
  exact (hq.dvd_mul.mp hq1).imp
    (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
    (fun hqv => hq.dvd_of_dvd_pow (hqv.trans hvn))

/-- Converse using only the canonical candidate and the deficiency equality.
Its residue modulo four follows from oddness of the square. -/
theorem reconstruct {s : ℕ} (hs : Odd s) :
    let N := s ^ 2
    let D := Nat.gcd N (sigma 1 N)
    let p := 2 * (N / D) - 1
    sigma 1 N + D = 2 * N → p.Prime → ¬ p ∣ s → p % 4 = 1 ∧ (p * N).Perfect := by
  intro N D p he hp hps
  let u := N / D
  have en : D * u = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ho : Odd u := (show Odd (s ^ 2) from hs.pow).of_dvd_nat ⟨D, en.symm.trans (Nat.mul_comm _ _)⟩
  have hu := Nat.odd_iff.mp ho
  have ep : p + 1 = 2 * u := by change 2 * u - 1 + 1 = 2 * u; omega
  have ed : sigma 1 N = D * p := by
    have eq : D * (p + 1) = 2 * N := by rw [ep]; nlinarith
    rw [mul_add, mul_one] at eq
    omega
  refine ⟨by omega, (perfect_eq hp hs hps).mpr ?_⟩
  change (p + 1) * sigma 1 N = 2 * (p * N)
  rw [ed, ep, ← en]
  ring

theorem unique_prime {p q s : ℕ} (hs : Odd s)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hps : ¬ p ∣ s) (h : (p * s ^ 2).Perfect)
    (hq : q.Prime) (hq4 : q % 4 = 1) (hqs : ¬ q ∣ s) (h' : (q * s ^ 2).Perfect) :
    p = q := by
  exact (normalize hp hp4 hs hps h).2.2.2.2.1.trans
    (normalize hq hq4 hs hqs h').2.2.2.2.1.symm

/-- For every unitary factorization, one entire divisor sum divides D. -/
theorem split_charge {p D s : ℕ} (hp : p.Prime) (he : sigma 1 (s ^ 2) = D * p)
    (x y : ℕ) (hs : s = x * y) (hc : Nat.Coprime x y) :
    sigma 1 (x ^ 2) ∣ D ∨ sigma 1 (y ^ 2) ∣ D := by
  rw [hs, mul_pow, isMultiplicative_sigma.map_mul_of_coprime
    ((hc.pow_left 2).pow_right 2)] at he
  have hd : p ∣ sigma 1 (x ^ 2) * sigma 1 (y ^ 2) := he.symm ▸ dvd_mul_left _ _
  rcases hp.dvd_mul.mp hd with h | h
  · right
    apply (Nat.mul_dvd_mul_iff_right hp.pos).mp
    rw [← he, mul_comm (sigma 1 (x ^ 2))]
    exact mul_dvd_mul_left _ h
  · left
    apply (Nat.mul_dvd_mul_iff_right hp.pos).mp
    rw [← he]
    exact mul_dvd_mul_left _ h

theorem square_sum_lower {s x : ℕ} (hx : 1 < x) (hd : x ∣ s) :
    s.minFac ^ 2 + s.minFac + 1 ≤ sigma 1 (x ^ 2) := by
  have hq : s.minFac ≤ x := Nat.minFac_le_of_dvd hx hd
  have hs : x < x ^ 2 := by nlinarith
  have hn : x ^ 2 ≠ 0 := by omega
  have sub : ({1, x, x ^ 2} : Finset ℕ) ⊆ (x ^ 2).divisors := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hn⟩
    rcases hz with rfl | rfl | rfl
    · exact one_dvd _
    · exact dvd_pow_self _ (by decide : 2 ≠ 0)
    · exact dvd_refl _
  rw [sigma_one_apply]
  have hsum : (∑ z ∈ ({1, x, x ^ 2} : Finset ℕ), z) ≤ ∑ z ∈ (x ^ 2).divisors, z :=
    sum_le_sum_of_subset sub
  rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton] at hsum
  nlinarith

theorem converse (h : OMA.R_oeis_a353639_R1_H1_R1.H1) : H1 := by
  intro s hs _ N D u he _ _ hp
  by_contra hps
  obtain ⟨h4, hperf⟩ := reconstruct hs he hp hps
  exact h _ _ hp h4 hs hps hperf

theorem main : H1 → H2 → OMA.R_oeis_a353639_R1_H1_R1.H1 := by
  intro obstruction split p s hp hp4 hs hps hperf
  obtain ⟨_, he, _, hσ, ep, _, _⟩ := normalize hp hp4 hs hps hperf
  let D := Nat.gcd (s ^ 2) (sigma 1 (s ^ 2))
  have charge := split_charge hp hσ
  have hs1 : 1 < s := by
    by_contra! hn
    have hh := hs.pos
    rw [show s = 1 by omega] at ep
    have : p = 1 := by simpa using ep
    exact hp.ne_one this
  obtain ⟨x, y, hx, hy, hxy, hc⟩ := split s hs hs1 he
  have hd : 0 < D := Nat.gcd_pos_of_pos_left _ (pow_pos hs.pos _)
  have lower : s.minFac ^ 2 + s.minFac + 1 ≤ D := by
    rcases charge x y hxy hc with h | h
    · exact (square_sum_lower hx ⟨y, hxy⟩).trans (Nat.le_of_dvd hd h)
    · exact (square_sum_lower hy ⟨x, hxy.trans (Nat.mul_comm _ _)⟩).trans
        (Nat.le_of_dvd hd h)
  apply hps
  rw [ep]
  exact obstruction s hs hs1 he lower charge (ep ▸ hp)

end OMA.R_oeis_a353639_R1_H1_R1_H1_R1

