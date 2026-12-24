import OMAReductions.R_oeis_a246133_R1_H1_R1

/-!
# Half-interval test for sixth-power divisibility

Credit: @ihor-sokoliuk

We use the factorial identity `cb_mul_fact` proved by @Pampasgras in the root reduction.
Pairing indices j and p−j replaces the two numerator factors by j(p−j)+2p².
Consequently the terms omitting three or more factors contribute a multiple of p⁶.
All calculations take place in the naturals. Each omitted subset is counted once.
-/

namespace OMA.R_oeis_a246133_R1_H1_R1_H2_R2

open Finset

/-- The open test only concerns primes for which the single-omission sum vanishes
modulo p². Then one needs two more digits of that sum and two of the double sum. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    let s := Ico 1 (p / 2 + 1)
    let E := fun i : ℕ => ∑ t ∈ s.powersetCard i, ∏ j ∈ s \ t, j * (p - j)
    p ^ 2 ∣ E 1 → ¬ p ^ 2 ∣ E 1 / p ^ 2 + 2 * E 2

/-- A finite product expanded through degree two, with an integral remainder. -/
def H2 : Prop :=
  ∀ (s : Finset ℕ) (D : ℕ → ℕ) (x : ℕ), 2 ≤ s.card →
    let E := fun i : ℕ => ∑ t ∈ s.powersetCard i, ∏ j ∈ s \ t, D j
    ∃ r : ℕ, (∏ j ∈ s, (x + D j)) =
      (∏ j ∈ s, D j) + x * E 1 + x ^ 2 * E 2 + x ^ 3 * r

theorem pair_half (p : ℕ) (ho : Odd p) (f : ℕ → ℕ) :
    (∏ j ∈ Ico 1 p, f j) = ∏ j ∈ Ico 1 (p / 2 + 1), f j * f (p - j) := by
  obtain ⟨k, hk⟩ := ho
  rw [prod_mul_distrib, prod_Ico_reflect f 1 (n := p) (by omega),
    show p + 1 - (p / 2 + 1) = p / 2 + 1 by omega, Nat.add_sub_cancel,
    prod_Ico_consecutive f (by omega) (by omega)]

theorem paired_product (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    let s := Ico 1 (p / 2 + 1)
    let D := fun j : ℕ => j * (p - j)
    (∏ j ∈ s, D j) = (p - 1).factorial ∧
    Nat.centralBinom p * (p - 1).factorial = 2 * ∏ j ∈ s, (2 * p ^ 2 + D j) := by
  have ho := hp.odd_of_ne_two (by omega)
  constructor
  · have hf := prod_Ico_id_eq_factorial (p - 1)
    rw [Nat.sub_add_cancel hp.one_le, pair_half p ho] at hf
    exact hf
  · have hb := OMA.R_oeis_a246133_R1.cb_mul_fact (p - 1)
    rw [Nat.sub_add_cancel hp.one_le, pair_half p ho] at hb
    rw [hb]
    apply congrArg (fun x : ℕ => 2 * x)
    apply prod_congr rfl
    intro j hj
    have hjp : j ≤ p := by
      have := (mem_Ico.mp hj).2
      omega
    change (p + j) * (p + (p - j)) = 2 * p ^ 2 + j * (p - j)
    generalize he : p - j = b
    rw [show p = j + b by omega]
    ring

/-- This works for every divisor of p⁴, including both moduli used below. -/
theorem paired_test (h : H2) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (m : ℕ) (hm : m ∣ p ^ 4) :
    let s := Ico 1 (p / 2 + 1)
    let E := fun i : ℕ => ∑ t ∈ s.powersetCard i, ∏ j ∈ s \ t, j * (p - j)
    p ^ 2 * m ∣ Nat.centralBinom p - 2 ↔ m ∣ E 1 + p ^ 2 * (2 * E 2) := by
  intro s E
  have hs : 2 ≤ s.card := by simp only [s, Nat.card_Ico]; omega
  obtain ⟨hf, hb⟩ := paired_product p hp hp5
  obtain ⟨r, hr⟩ := h s (fun j => j * (p - j)) (2 * p ^ 2) hs
  change (∏ j ∈ s, (2 * p ^ 2 + j * (p - j))) =
    (∏ j ∈ s, j * (p - j)) + 2 * p ^ 2 * E 1 + (2 * p ^ 2) ^ 2 * E 2 +
      (2 * p ^ 2) ^ 3 * r at hr
  rw [hf] at hr
  have heq : (Nat.centralBinom p - 2) * (p - 1).factorial =
      p ^ 2 * (E 1 + p ^ 2 * (2 * E 2) + p ^ 4 * (4 * r)) * 4 := by
    rw [Nat.sub_mul, hb, hr]
    exact Nat.sub_eq_of_eq_add (by ring)
  have hdiv : p ^ 2 * m ∣ p ^ 6 := by
    rw [show p ^ 6 = p ^ 2 * p ^ 4 by ring]
    exact mul_dvd_mul_left _ hm
  have hfac : Nat.Coprime (p ^ 2 * m) (p - 1).factorial :=
    ((hp.coprime_factorial_of_lt (show p - 1 < p by omega)).pow_left 6).of_dvd_left hdiv
  have h4 : Nat.Coprime (p ^ 2 * m) 4 :=
    ((Nat.coprime_of_lt_prime (by decide) (show 4 < p by omega) hp).pow_left 6).of_dvd_left hdiv
  have hcancel : ∀ a b : ℕ, Nat.Coprime (p ^ 2 * m) b →
      (p ^ 2 * m ∣ a * b ↔ p ^ 2 * m ∣ a) :=
    fun a b hcop => ⟨hcop.dvd_of_dvd_mul_right, fun ha => dvd_mul_of_dvd_left ha b⟩
  rw [← hcancel _ _ hfac, heq, hcancel _ _ h4,
    Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _), Nat.dvd_add_left (dvd_mul_of_dvd_left hm _)]

/-- The initial divisibility check selects precisely the Wolstenholme primes. -/
theorem first_test (h : H2) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    let s := Ico 1 (p / 2 + 1)
    p ^ 4 ∣ Nat.centralBinom p - 2 ↔
      p ^ 2 ∣ ∑ t ∈ s.powersetCard 1, ∏ j ∈ s \ t, j * (p - j) := by
  have ht := paired_test h p hp hp5 (p ^ 2) (pow_dvd_pow p (by decide))
  dsimp only at ht
  rw [← pow_add, Nat.dvd_add_left (Nat.dvd_mul_right _ _)] at ht
  exact ht

theorem sixth_test (h : H2) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    let s := Ico 1 (p / 2 + 1)
    let E := fun i : ℕ => ∑ t ∈ s.powersetCard i, ∏ j ∈ s \ t, j * (p - j)
    p ^ 6 ∣ Nat.centralBinom p - 2 ↔
      p ^ 2 ∣ E 1 ∧ p ^ 2 ∣ E 1 / p ^ 2 + 2 * E 2 := by
  intro s E
  have ht := paired_test h p hp hp5 (p ^ 4) dvd_rfl
  rw [← pow_add] at ht
  have split (hd : p ^ 2 ∣ E 1) :
      p ^ 4 ∣ E 1 + p ^ 2 * (2 * E 2) ↔ p ^ 2 ∣ E 1 / p ^ 2 + 2 * E 2 := by
    have he : E 1 + p ^ 2 * (2 * E 2) = p ^ 2 * (E 1 / p ^ 2 + 2 * E 2) := by
      rw [mul_add, Nat.mul_div_cancel' hd]
    rw [he, show p ^ 4 = p ^ 2 * p ^ 2 by ring, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)]
  constructor
  · intro hd
    have hs := (first_test h p hp hp5).mp ((pow_dvd_pow p (by decide : 4 ≤ 6)).trans hd)
    exact ⟨hs, (split hs).mp (ht.mp hd)⟩
  · rintro ⟨hs, hd⟩
    exact ht.mpr ((split hs).mpr hd)

theorem main : H1 → H2 → OMA.R_oeis_a246133_R1_H1_R1.H2 := by
  intro h1 h2 p hp hp5 hd
  obtain ⟨ha, hb⟩ := (sixth_test h2 p hp hp5).mp hd
  exact h1 p hp hp5 ha hb

theorem converse (h : OMA.R_oeis_a246133_R1_H1_R1.H2) (h2 : H2) : H1 := by
  intro p hp hp5 s E ha hb
  exact h p hp hp5 ((sixth_test h2 p hp hp5).mpr ⟨ha, hb⟩)

end OMA.R_oeis_a246133_R1_H1_R1_H2_R2

