import OMAReductions.R_OeisA250131_conjecture_2_R1

-- Credit: @ihor-sokoliuk
/-!
# Carry sums for the coverage step of A250131

The carry across the boundary after i+1 decimal digits is the quotient
of three times the low block by 10^(i+1). A carry of two counts twice.
The weighted sum below eliminates all intermediate digit sums.
-/

namespace OMA.R_OeisA250131_conjecture_2_R1_H3_R2

open OeisA250131 Finset

/-- One decimal multiplication step, including the sharp digit bound. -/
def H1 : Prop :=
  ∀ L x : ℕ, x < 10^L →
    (Nat.digits 10 (3*x)).sum + 9 * (∑ i ∈ range L,
      3 * (x % 10^(i+1)) / 10^(i+1)) = 3 * (Nat.digits 10 x).sum ∧
    (Nat.digits 10 x).sum ≤ 9*L ∧
    ((Nat.digits 10 x).sum = 9*L → x+1 = 10^L)

/-- Coverage in terms of the carries alone. The gap must have exactly
one prime factor above three, with multiplicity one. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → ∃ n i j : ℕ, 2 * (p*2^i*3^j) < n ∧
    10^(p*2^i*3^j) < 3^n ∧
    3^(n-2) = p*2^i*3^j + ∑ r ∈ range n, 3^(n-1-r) *
      (∑ z ∈ range (r+1), 3 * (3^r % 10^(z+1)) / 10^(z+1))

theorem units (x : ℕ) :
    (Nat.digits 10 x).sum = x % 10 + (Nat.digits 10 (x / 10)).sum := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx, List.sum_cons]

/-- Finite decimal floor sum with one more available digit than boundaries. -/
theorem floors (L x : ℕ) (hx : x < 10^(L+1)) :
    (Nat.digits 10 x).sum + 9 * (∑ i ∈ range L, x / 10^(i+1)) = x := by
  induction L generalizing x with
  | zero =>
    have lt : x < 10 := hx
    rw [units x, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
    simp
  | succ L ih =>
    have hs : x / 10 < 10^(L+1) := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      exact (pow_succ 10 (L+1)) ▸ hx
    have hrec := ih (x / 10) hs
    have shift (i : ℕ) : x / 10^(i+1+1) = (x / 10) / 10^(i+1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ' 10 (i+1)]
    rw [units x, sum_range_succ']
    simp only [shift, zero_add, pow_one]
    have := Nat.mod_add_div x 10
    omega

/-- Solving the carry recurrence over the first n multiplications. -/
theorem weighted (d c : ℕ → ℕ) (start : d 0 = 1)
    (step : ∀ r, d (r+1) + 9*c r = 3*d r) (n : ℕ) :
    d n + 9 * (∑ r ∈ range n, 3^(n-1-r)*c r) = 3^n := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    have shift : (∑ r ∈ range n, 3^(n+1-1-r)*c r) =
        3 * (∑ r ∈ range n, 3^(n-1-r)*c r) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      rw [mem_range] at hr
      rw [show n+1-1-r = (n-1-r)+1 by omega, pow_succ', mul_assoc]
    rw [sum_range_succ, shift, show n+1-1-n = 0 by omega, pow_zero, one_mul, pow_succ]
    have := step n
    omega

theorem index_bound (h : H1) (n q : ℕ) (hq : 2 ≤ q)
    (eq : (Nat.digits 10 (3^n)).sum = 9*q) : 2*q < n := by
  by_contra! hn
  have gap : (9:ℕ)^q + 1 < 10^q := by
    clear eq hn
    induction q, hq using Nat.le_induction with
    | base => decide
    | succ q _ ih =>
      rw [pow_succ, pow_succ]
      omega
  have le := Nat.pow_le_pow_right (by decide : 0 < 3) hn
  rw [pow_mul, show (3:ℕ)^2 = 9 by decide] at le
  have lim : (3:ℕ)^n + 1 < 10^q := lt_of_le_of_lt (Nat.add_le_add_right le 1) gap
  exact lim.ne ((h q (3^n) (by omega)).2.2 eq)

/-- A stronger size test. The only way to reach digit sum 9q below
10^q is with q nines, and neither 10^q nor 10^q-1 is 1 or 3 modulo 8. -/
theorem magnitude_bound (h : H1) (n q : ℕ) (hq : 3 ≤ q)
    (eq : (Nat.digits 10 (3^n)).sum = 9*q) : 10^q < (3:ℕ)^n := by
  have res : (3:ℕ)^n % 8 = 1 ∨ (3:ℕ)^n % 8 = 3 := by
    clear eq
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with hi | hi <;> rw [hi] <;> decide
  have dvd : 8 ∣ (10:ℕ)^q :=
    (show 8 ∣ (10:ℕ)^3 by decide).trans (pow_dvd_pow 10 hq)
  by_contra! le
  have lt : (3:ℕ)^n < 10^q := by omega
  have := (h q _ lt).2.2 eq
  omega

/-- Full valuations in the denominator determine the two exponents.
The factor 9 is removed here only under its explicit divisibility hypothesis. -/
theorem normalize (x p : ℕ) (hx : 9 ∣ x) (hp : p.Prime) (gt : 3 < p) :
    x / (3^padicValNat 3 x * 2^padicValNat 2 x) = p ↔
      ∃ i j : ℕ, x = 9*(p*2^i*3^j) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fact p.Prime := ⟨hp⟩
  constructor
  · intro he
    have nz : x ≠ 0 := by
      intro z
      rw [z, Nat.zero_div] at he
      omega
    have v3 : 2 ≤ padicValNat 3 x :=
      (padicValNat_dvd_iff_le nz).mp (show 3^2 ∣ x from hx)
    have dv : 3^padicValNat 3 x * 2^padicValNat 2 x ∣ x :=
      (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)).mul_dvd_of_dvd_of_dvd
        pow_padicValNat_dvd pow_padicValNat_dvd
    refine ⟨padicValNat 2 x, padicValNat 3 x - 2, ?_⟩
    have hmul := Nat.div_mul_cancel dv
    rw [he] at hmul
    calc
      x = p * (3^padicValNat 3 x * 2^padicValNat 2 x) := hmul.symm
      _ = _ := by
        conv_lhs => rw [show padicValNat 3 x = padicValNat 3 x - 2 + 2 by omega, pow_add]
        ring
  · rintro ⟨i, j, he⟩
    have eq : x = p * (3^(j+2)*2^i) := by rw [he, pow_add]; ring
    have v3 : padicValNat 3 x = j+2 := by
      rw [eq, padicValNat.mul hp.ne_zero (by positivity),
        padicValNat_primes (by omega : 3 ≠ p),
        padicValNat_mul_pow_left _ _ (by decide : 3 ≠ 2), zero_add]
    have v2 : padicValNat 2 x = i := by
      rw [eq, padicValNat.mul hp.ne_zero (by positivity),
        padicValNat_primes (by omega : 2 ≠ p),
        padicValNat_mul_pow_right _ _ (by decide : 2 ≠ 3), zero_add]
    rw [v3, v2, eq, Nat.mul_div_cancel _ (by positivity)]

/-- For n at least two, the decimal digit sum is divisible by nine. -/
theorem forced_nine (n : ℕ) (hn : 2 ≤ n) : 9 ∣ (Nat.digits 10 (3^n)).sum :=
  (Nat.nine_dvd_iff _).mp (pow_dvd_pow 3 hn)

/-- The identity between the normalized sum and a gap in the weighted carries. -/
theorem gap_iff (h : H1) (n q : ℕ) (hn : 2 ≤ n) :
    (Nat.digits 10 (3^n)).sum = 9*q ↔
      3^(n-2) = q + ∑ r ∈ range n, 3^(n-1-r) *
        (∑ z ∈ range (r+1), 3 * (3^r % 10^(z+1)) / 10^(z+1)) := by
  let d := fun r : ℕ => (Nat.digits 10 (3^r)).sum
  let c := fun r : ℕ => ∑ z ∈ range (r+1), 3 * (3^r % 10^(z+1)) / 10^(z+1)
  have step (r : ℕ) : d (r+1) + 9*c r = 3*d r := by
    have small := Nat.pow_le_pow_left (by decide : 3 ≤ 10) r
    have lt : 3^r < (10:ℕ)^(r+1) := by
      rw [pow_succ]
      have := Nat.one_le_pow r 10 (by decide)
      omega
    unfold d
    rw [pow_succ' 3 r]
    exact (h _ _ lt).1
  have total := weighted d c (by decide) step n
  have split : (3:ℕ)^n = 9 * 3^(n-2) := by
    rw [show (9:ℕ) = 3^2 by decide, ← pow_add, Nat.add_sub_of_le hn]
  rw [split] at total
  change d n = 9*q ↔ 3^(n-2) = q + ∑ r ∈ range n, 3^(n-1-r)*c r
  omega

/-- Shift by two in b and separate the two prepended primes. -/
theorem coverage_iff (h : H1) : H2 ↔ OMA.R_OeisA250131_conjecture_2_R1.H3 := by
  constructor
  · intro cover p hp
    by_cases small : p ≤ 3
    · have := hp.two_le
      rcases show p = 2 ∨ p = 3 by omega with rfl | rfl
      · exact ⟨1, by decide, rfl⟩
      exact ⟨2, by decide, rfl⟩
    obtain ⟨n, i, j, bound, _, eq⟩ := cover p hp (by omega)
    have pos : 0 < p*2^i*3^j := by have := hp.pos; positivity
    have hn : 2 ≤ n := by omega
    have ds := (gap_iff h n _ hn).mpr eq
    have he : a n = p := (normalize _ _ (forced_nine n hn) hp (by omega)).mpr ⟨i,j,ds⟩
    refine ⟨n+2, by omega, ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact he
  · intro parent p hp gt
    obtain ⟨k, hk, val⟩ := parent p hp
    have low : 4 ≤ k := by
      by_contra! lt
      interval_cases k <;> norm_num [b, a_1] at val <;> omega
    let n := k-2
    have hn : 2 ≤ n := by unfold n; omega
    have he : a n = p := by
      rw [show k = (n-1)+3 by unfold n; omega] at val
      change a (n-1+1) = p at val
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at val
    obtain ⟨i,j,eq⟩ := (normalize _ _ (forced_nine n hn) hp gt).mp he
    have le : p ≤ p*2^i*3^j :=
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2:ℕ)^i)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    exact ⟨n,i,j,index_bound h n _ (by omega) eq,
      magnitude_bound h n _ (by omega) eq,(gap_iff h n _ hn).mp eq⟩

theorem main : H1 → H2 → OMA.R_OeisA250131_conjecture_2_R1.H3 := by
  intro step
  exact (coverage_iff step).mp

end OMA.R_OeisA250131_conjecture_2_R1_H3_R2
