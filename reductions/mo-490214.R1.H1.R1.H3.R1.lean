import OMAReductions.R_mo_490214_R1_H1_R1
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

namespace OMA.R_mo_490214_R1_H1_R1_H3_R1

noncomputable section
open Polynomial Finset IsLocalRing

/-- Dyadic form of von Staudt--Clausen, with the residue specified. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k →
    ∃ b : (PadicAlgCl.valued 2).v.valuationSubring,
      (b : PadicAlgCl 2) = algebraMap ℚ (PadicAlgCl 2) (2 * _root_.bernoulli (2*k)) ∧
      residue _ b = 1

/-- Both reduced half-index equations are singular. The two nonzero
residues have orders dividing the gcd of the shifted half-indices. -/
def H2 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → Even m → Even n → n+1 < 12*(m+1) →
    (∀ i j : ℕ, m = 2^i ∨ m+2 = 2^(i+1) → n = 2^j ∨ n+2 = 2^(j+1) → ¬ i.Coprime j) →
    (∀ i : ℕ, m.gcd n ≠ 2^i) →
    ∀ z : (PadicAlgCl.valued 2).v.valuationSubring,
      let x := residue _ z
      x ≠ 0 → x ≠ 1 → x^(m.gcd n) = 1 → (1-x)^(m.gcd n) = 1 →
      aeval (z : PadicAlgCl 2)
        (Polynomial.bernoulli (2*(m+1)) - C (_root_.bernoulli (2*(m+1)))) = 0 →
      aeval (z : PadicAlgCl 2)
        (Polynomial.bernoulli (2*(n+1)) - C (_root_.bernoulli (2*(n+1)))) ≠ 0

/-- At least one reduced half-index equation is simple at the residue.
A dyadic ratio of the shifted half-indices forces a Frobenius fixed point. -/
def H3 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → Even m → Even n → n+1 < 12*(m+1) →
    (∀ i j : ℕ, m = 2^i ∨ m+2 = 2^(i+1) → n = 2^j ∨ n+2 = 2^(j+1) → ¬ i.Coprime j) →
    n ≠ 2*m →
    ∀ z : (PadicAlgCl.valued 2).v.valuationSubring,
      let x := residue _ z
      x ≠ 0 → x ≠ 1 →
      x^(m+1) + (1-x)^(m+1) = 1 →
      x^(n+1) + (1-x)^(n+1) = 1 →
      (x^m ≠ (1-x)^m ∨ x^n ≠ (1-x)^n) →
      (∀ i : ℕ, n = 2^i*m ∨ m = 2^i ∨ n = 2^i ∨
        m+2 = 2^(i+1) ∨ n+2 = 2^(i+1) → x^(2^i) = x) →
      aeval (z : PadicAlgCl 2)
        (Polynomial.bernoulli (2*(m+1)) - C (_root_.bernoulli (2*(m+1)))) = 0 →
      aeval (z : PadicAlgCl 2)
        (Polynomial.bernoulli (2*(n+1)) - C (_root_.bernoulli (2*(n+1)))) ≠ 0

theorem residue_char :
    CharP (ResidueField (PadicAlgCl.valued 2).v.valuationSubring) 2 := by
  let v := (PadicAlgCl.valued 2).v
  apply CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
  rw [← map_ofNat (residue v.valuationSubring) 2, residue_eq_zero_iff,
    v.mem_maximalIdeal_iff]
  change Valued.v (2 : PadicAlgCl 2) < 1
  have h := PadicAlgCl.valuation_p 2
  norm_num at h
  rw [h]
  norm_num

section
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
variable [CharP (ResidueField A) 2]

omit [CharZero K] in
theorem choose_zero {n i : ℕ} (hn : Even n) (hi : Odd i) :
    (n.choose i : ResidueField A) = 0 := by
  cases n with
  | zero => simp [Nat.choose_eq_zero_of_lt hi.pos]
  | succ n =>
    cases i with
    | zero => simp at hi
    | succ i =>
      have h := congrArg (fun j : ℕ => (j : ResidueField A)) (Nat.add_one_mul_choose_eq n i)
      rw [Nat.cast_mul, Nat.cast_mul, CharTwo.natCast_eq_ite (n + 1), if_pos hn,
        CharTwo.natCast_eq_ite (i + 1), if_neg (Nat.not_even_iff_odd.mpr hi), zero_mul, mul_one] at h
      exact h.symm

theorem coefficient_lift
    (B : ∀ k : ℕ, 0 < k → ∃ b : A,
      (b : K) = algebraMap ℚ K (2 * _root_.bernoulli (2*k)) ∧ residue A b = 1)
    (n : ℕ) (hn : Even n) (i : ℕ) :
    ∃ c : A, (c : K) = algebraMap ℚ K (2 * _root_.bernoulli i * n.choose i) ∧
      residue A c = if i = 0 then 0 else (n.choose i : ResidueField A) := by
  by_cases hi : i = 0
  · subst i
    refine ⟨2, ?_, ?_⟩
    · simp [_root_.bernoulli_zero]
      exact map_ofNat A.subtype 2
    · rw [map_ofNat, CharTwo.two_eq_zero, if_pos rfl]
  rw [if_neg hi]
  rcases Nat.even_or_odd i with he | ho
  · obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp he
    obtain ⟨b, hb, hr⟩ := B k (by omega)
    exact ⟨b * n.choose (2*k), by simp [hb], by simp [hr]⟩
  · rw [choose_zero (A := A) hn ho]
    by_cases h : i = 1
    · subst i
      exact ⟨-(n.choose 1 : A), by norm_num [_root_.bernoulli_one], by
        rw [map_neg, map_natCast, choose_zero (A := A) hn ho, neg_zero]⟩
    · exact ⟨0, by simp [_root_.bernoulli_eq_zero_of_odd ho (by omega)], map_zero _⟩

theorem half_equation
    (B : ∀ k : ℕ, 0 < k → ∃ b : A,
      (b : K) = algebraMap ℚ K (2 * _root_.bernoulli (2*k)) ∧ residue A b = 1)
    {k : ℕ} (hk : 0 < k) (z : A)
    (hz : aeval (z : K) (Polynomial.bernoulli (2*k) - C (_root_.bernoulli (2*k))) = 0) :
    (residue A z)^k + (1-residue A z)^k = 1 := by
  let n := 2*k
  let x := residue A z
  have hn : Even n := even_iff_two_dvd.mpr (dvd_mul_right _ _)
  choose c hc hr using coefficient_lift B n hn
  obtain ⟨b, hb, hbr⟩ := B k hk
  have heq : ∑ i ∈ range (n+1), c i * z^(n-i) = b := by
    apply Subtype.ext
    change A.subtype _ = _
    rw [map_sum, hb]
    simp only [map_sub, aeval_C, Polynomial.bernoulli, map_sum,
      aeval_monomial, sub_eq_zero] at hz
    rw [map_mul, ← hz, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]
    change (c i : K) * (z : K)^(n-i) = _
    rw [hc, mul_assoc (2 : ℚ), map_mul, mul_assoc]
  have he := congrArg (residue A) heq
  simp only [map_sum, map_mul, map_pow, hr, hbr] at he
  have hs : (1+x)^n = 1 + x^n := by
    rw [add_pow]
    conv_rhs => rw [← he]
    rw [← Finset.sum_erase_add _ _ (show 0 ∈ range (n+1) by simp),
      ← Finset.sum_erase_add (range (n+1)) (fun i =>
        (if i = 0 then 0 else (n.choose i : ResidueField A)) * x^(n-i)) (by simp : 0 ∈ range (n+1))]
    simp only [if_true, zero_mul, add_zero, one_pow, Nat.sub_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one, one_mul]
    congr 1
    exact sum_congr rfl fun i hi => by rw [if_neg (mem_erase.mp hi).1, mul_comm]
  apply CharTwo.sq_injective
  change (x^k + (1-x)^k)^2 = 1^2
  rw [CharTwo.add_sq, ← pow_mul, ← pow_mul, Nat.mul_comm k 2, CharTwo.sub_eq_add,
    hs, one_pow, add_comm 1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

end

section
variable {F : Type} [Field F] [CharP F 2] {x : F} {m n : ℕ}

omit [CharP F 2] in
theorem singular_powers (hm : x^(m+1) + (1-x)^(m+1) = 1)
    (hs : x^m = (1-x)^m) : x^m = 1 ∧ (1-x)^m = 1 := by
  rw [pow_succ, pow_succ, ← hs, ← mul_add, add_sub_cancel, mul_one] at hm
  exact ⟨hm, hs.symm.trans hm⟩

theorem ratio_fixed (hm : x^(m+1) + (1-x)^(m+1) = 1)
    (hn : x^(n+1) + (1-x)^(n+1) = 1)
    (hs : x^m ≠ (1-x)^m ∨ x^n ≠ (1-x)^n)
    (i : ℕ) (hi : n = 2^i*m) : x^(2^i) = x := by
  have hp := congrArg (fun u : F => u^(2^i)) hm
  simp only [add_pow_char_pow, one_pow, pow_succ x m, pow_succ (1-x) m,
    mul_pow, ← pow_mul, Nat.mul_comm m (2^i), ← hi, sub_pow_char_pow] at hp
  rw [pow_succ, pow_succ] at hn
  have h : (x^(2^i)-x) * (x^n - (1-x)^n) = 0 := by linear_combination hp - hn
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  have e := sub_eq_zero.mp h
  exfalso
  rcases hs with h | h
  · apply h
    rw [hi, Nat.mul_comm, pow_mul, pow_mul] at e
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (by positivity : 2^i ≠ (0 : ℕ))).mp
    rw [sub_pow_char_pow, e, sub_self]
  · exact h e

theorem special_fixed (hm : x^(m+1) + (1-x)^(m+1) = 1)
    (i : ℕ) (hi : m = 2^i ∨ m+2 = 2^(i+1)) : x^(2^i) = x := by
  rcases hi with rfl | hi
  · rw [pow_succ, pow_succ, sub_pow_char_pow, one_pow] at hm
    have ht := CharTwo.two_eq_zero (R := F)
    linear_combination -(hm) + (x^(2^i) * x - x) * ht
  · have h : x^(2^(i+1)) * (1-x) + (1-x)^(2^(i+1)) * x = x * (1-x) := by
      rw [← hi, pow_succ x (m+1), pow_succ (1-x) (m+1)]
      linear_combination x * (1-x) * hm
    rw [sub_pow_char_pow, one_pow] at h
    apply CharTwo.sq_injective
    change (x^(2^i))^2 = x^2
    rw [← pow_mul, ← pow_succ]
    have ht := CharTwo.two_eq_zero (R := F)
    linear_combination h + (x^(2^(i+1))*x - x^2) * ht

omit [CharP F 2] in
theorem gcd_powers (hm : x^m = 1) (hn : x^n = 1) : x^(m.gcd n) = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hm)
    (orderOf_dvd_iff_pow_eq_one.mpr hn))

theorem no_pure_two (hx : x ≠ 1) (h : x^m = 1) (i : ℕ) : m ≠ 2^i := by
  rintro rfl
  apply hx
  apply sub_eq_zero.mp
  apply (pow_eq_zero_iff (by positivity : 2^i ≠ (0 : ℕ))).mp
  rw [sub_pow_char_pow, one_pow, h, sub_self]

end

section
variable {F : Type} [Field F] {x : F}

theorem periods_not_coprime (hx : x ≠ 0) (hx' : x ≠ 1)
    {i j : ℕ} (hi : x^(2^i) = x) (hj : x^(2^j) = x) : ¬ i.Coprime j := by
  have hp (a : ℕ) (h : x^(2^a) = x) : x^(2^a-1) = 1 := by
    apply mul_right_cancel₀ hx
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow a 2 (by decide) : 1 ≤ 2^a), h, one_mul]
  intro h
  have he := gcd_powers (hp i hi) (hp j hj)
  rw [Nat.pow_sub_one_gcd_pow_sub_one, h.gcd_eq_one] at he
  exact hx' (by simpa using he)

end

theorem shifted_index {M : ℕ} (hM : 4 ≤ M) (heM : Even M) (hvM : padicValNat 2 M = 1) :
    ∃ m : ℕ, 0 < m ∧ Even m ∧ M = 2*(m+1) := by
  have h : ¬ 2^2 ∣ M := fun hd =>
    (by omega : ¬ 2 ≤ padicValNat 2 M) ((padicValNat_dvd_iff_le (by omega : M ≠ 0)).mp hd)
  rw [Nat.even_iff] at heM
  norm_num at h
  exact ⟨M/2-1, by omega, Nat.even_iff.mpr (by omega), by omega⟩

theorem main : H1 → H2 → H3 → OMA.R_mo_490214_R1_H1_R1.H3 := by
  intro B hs hr M N hM hMN heM heN hlim hvM hvN z hz hw hMz hNz
  obtain ⟨m, hm, em, rfl⟩ := shifted_index hM heM hvM
  obtain ⟨n, hn, en, rfl⟩ := shifted_index (by omega) heN hvN
  have hmn : m < n := by omega
  have hlim' : n+1 < 12*(m+1) := by omega
  let v := (PadicAlgCl.valued 2).v
  let A := v.valuationSubring
  let : CharP (ResidueField A) 2 := residue_char
  have vz : v z = 1 := by
    apply Subtype.ext
    exact hz
  have vw : v (1-z) = 1 := by
    apply Subtype.ext
    exact hw
  let u : A := ⟨z, vz.le⟩
  let x := residue A u
  have hx : x ≠ 0 := by
    rw [show x = residue A u from rfl, ne_eq, residue_eq_zero_iff, v.mem_maximalIdeal_iff]
    exact not_lt_of_ge vz.ge
  have hx' : x ≠ 1 := by
    intro h
    have h0 : residue A (1-u) = 0 := by rw [map_sub, map_one, show residue A u = 1 from h, sub_self]
    rw [residue_eq_zero_iff, v.mem_maximalIdeal_iff] at h0
    exact (not_lt_of_ge vw.ge) h0
  have fx : x^(m+1) + (1-x)^(m+1) = 1 := half_equation B (by omega) u hMz
  have gx : x^(n+1) + (1-x)^(n+1) = 1 := half_equation B (by omega) u hNz
  have hp (i j : ℕ) (hi : m = 2^i ∨ m+2 = 2^(i+1))
      (hj : n = 2^j ∨ n+2 = 2^(j+1)) : ¬ i.Coprime j :=
    periods_not_coprime hx hx' (special_fixed fx i hi) (special_fixed gx j hj)
  by_cases h : x^m ≠ (1-x)^m ∨ x^n ≠ (1-x)^n
  · have hne : n ≠ 2*m := by
      intro e
      have hf := ratio_fixed fx gx h 1 (by simpa using e)
      exact periods_not_coprime hx hx' hf hf (by decide)
    apply hr m n hm hmn em en hlim' hp hne u hx hx' fx gx h _ hMz hNz
    rintro i (hi | hi | hi | hi | hi)
    · exact ratio_fixed fx gx h i hi
    · exact special_fixed fx i (Or.inl hi)
    · exact special_fixed gx i (Or.inl hi)
    · exact special_fixed fx i (Or.inr hi)
    · exact special_fixed gx i (Or.inr hi)
  · push Not at h
    obtain ⟨a, b⟩ := singular_powers fx h.1
    obtain ⟨c, d⟩ := singular_powers gx h.2
    have hg := gcd_powers a c
    exact hs m n hm hmn em en hlim' hp (no_pure_two hx' hg) u hx hx' hg
      (gcd_powers b d) hMz hNz

end

end OMA.R_mo_490214_R1_H1_R1_H3_R1
