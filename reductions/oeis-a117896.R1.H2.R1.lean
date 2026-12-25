import OMAReductions.R_oeis_a117896_R1
import Mathlib

/-!
# A117896, the large exponent case via a fixed weak abc estimate

The two other powers cannot both require exponent three by the parent's
`interval_prime_power` and `exponent_unique`. A pair of exponents at least ten
and five suffices. Normalizing by the gcd gives a quantitative gap estimate
with that gcd retained on the left. Only the weak abc estimate is conjectural.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_oeis_a117896_R1_H2_R1

open OMA.S_oeis_a117896

/-- The fixed weak abc estimate with exponent 6/5, in integer form. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ x y z : ℕ, 0 < x → 0 < y → x + y = z → Nat.Coprime x y →
    z ^ 5 ≤ C * (∏ p ∈ (x * y * z).primeFactors, p) ^ 6

/-- Gcd reduction of two powers, with the squarefree support of the resulting sum. -/
def H2 : Prop :=
  ∀ a b i j : ℕ, 0 < a → 0 < b → a ^ i < b ^ j →
    let g := Nat.gcd (a ^ i) (b ^ j)
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x + y = z ∧ Nat.Coprime x y ∧
      g * x = a ^ i ∧ g * z = b ^ j ∧ (∏ p ∈ (x * y * z).primeFactors, p) ∣ a * b * y

/-- The gcd costs nothing in the gap estimate, and even gives an extra factor. -/
theorem gap {C : ℕ}
    (abc : ∀ x y z : ℕ, 0 < x → 0 < y → x + y = z → Nat.Coprime x y →
      z ^ 5 ≤ C * (∏ p ∈ (x * y * z).primeFactors, p) ^ 6)
    (norm : H2) {a b i j : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a ^ i < b ^ j) :
    Nat.gcd (a ^ i) (b ^ j) * (b ^ j) ^ 5 ≤ C * (a * b * (b ^ j - a ^ i)) ^ 6 := by
  let g := Nat.gcd (a ^ i) (b ^ j)
  obtain ⟨x, y, z, hx, hy, he, hc, ex, ez, hd⟩ := norm a b i j ha hb h
  have hy' : g * y = b ^ j - a ^ i := by
    have sum : a ^ i + g * y = b ^ j := by
      calc
        _ = g * x + g * y := congrArg (fun t => t + g * y) ex.symm
        _ = g * z := by rw [← mul_add, he]
        _ = _ := ez
    omega
  have red : z ^ 5 ≤ C * (a * b * y) ^ 6 :=
    (abc x y z hx hy he hc).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd (by positivity) hd) _))
  calc
    _ = g * (g * z) ^ 5 := congrArg (fun t => g * t ^ 5) ez.symm
    _ = g ^ 6 * z ^ 5 := by ring
    _ ≤ g ^ 6 * (C * (a * b * y) ^ 6) := Nat.mul_le_mul_left _ red
    _ = C * (a * b * (g * y)) ^ 6 := by ring
    _ = _ := by rw [hy']

theorem ordered_bound {C : ℕ}
    (abc : ∀ x y z : ℕ, 0 < x → 0 < y → x + y = z → Nat.Coprime x y →
      z ^ 5 ≤ C * (∏ p ∈ (x * y * z).primeFactors, p) ^ 6)
    (norm : H2) {n a b i j : ℕ} (ha : 0 < a) (hb : 0 < b)
    (lo : n ^ 2 < a ^ i) (h : a ^ i < b ^ j) (hi : b ^ j < (n + 1) ^ 2) :
    n ^ 10 ≤ C * (a * b * (2 * n)) ^ 6 := by
  have hg : 0 < Nat.gcd (a ^ i) (b ^ j) := Nat.gcd_pos_of_pos_left _ (pow_pos ha i)
  have hd : b ^ j - a ^ i ≤ 2 * n := by
    have : b ^ j ≤ 2 * n + a ^ i := by nlinarith
    omega
  calc
    n ^ 10 = (n ^ 2) ^ 5 := by ring
    _ ≤ (b ^ j) ^ 5 := Nat.pow_le_pow_left (lo.trans h).le _
    _ ≤ Nat.gcd (a ^ i) (b ^ j) * (b ^ j) ^ 5 := Nat.le_mul_of_pos_left _ hg
    _ ≤ _ := (gap abc norm ha hb h).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hd) _))

/-- A uniform cutoff for all such pairs, without primality restrictions. -/
theorem pair_bound {C : ℕ}
    (abc : ∀ x y z : ℕ, 0 < x → 0 < y → x + y = z → Nat.Coprime x y →
      z ^ 5 ≤ C * (∏ p ∈ (x * y * z).primeFactors, p) ^ 6)
    (norm : H2) {n a b i j : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hi : 10 ≤ i) (hj : 5 ≤ j)
    (alo : n ^ 2 < a ^ i) (ahi : a ^ i < (n + 1) ^ 2)
    (blo : n ^ 2 < b ^ j) (bhi : b ^ j < (n + 1) ^ 2) (hne : a ^ i ≠ b ^ j) :
    n ^ 2 ≤ C ^ 5 * 2 ^ 48 := by
  have hn : 0 < n := by
    by_contra! hz
    rw [show n = 0 by omega] at ahi
    exact (pow_pos ha i).not_ge (Nat.lt_one_iff.mp ahi).le
  have hs : n + 1 ≤ 2 * n := by omega
  have asmall : a ^ 5 ≤ 2 * n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = a ^ 10 := by ring
      _ ≤ a ^ i := Nat.pow_le_pow_right ha hi
      _ ≤ _ := ahi.le.trans (Nat.pow_le_pow_left hs 2)
  have bsmall : b ^ 5 ≤ (2 * n) ^ 2 :=
    (Nat.pow_le_pow_right hb hj).trans (bhi.le.trans (Nat.pow_le_pow_left hs 2))
  have hbound : n ^ 10 ≤ C * (a * b * (2 * n)) ^ 6 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ordered_bound abc norm ha hb alo h bhi
    · rw [mul_comm a b]
      exact ordered_bound abc norm hb ha blo h ahi
  have hprod : (a * b * (2 * n)) ^ 5 ≤ (2 * n) ^ 8 := by
    calc
      _ = (a ^ 5 * b ^ 5) * (2 * n) ^ 5 := by rw [mul_pow, mul_pow a b]
      _ ≤ (2 * n * (2 * n) ^ 2) * (2 * n) ^ 5 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul asmall bsmall)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hn 48)
  calc
    n ^ 2 * n ^ 48 = (n ^ 10) ^ 5 := by ring
    _ ≤ (C * (a * b * (2 * n)) ^ 6) ^ 5 := Nat.pow_le_pow_left hbound _
    _ = C ^ 5 * ((a * b * (2 * n)) ^ 5) ^ 6 := by ring
    _ ≤ C ^ 5 * ((2 * n) ^ 8) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod _)
    _ = C ^ 5 * 2 ^ 48 * n ^ 48 := by ring

/-- Among two distinct other values in a square interval, one has exponent at least five. -/
theorem second_power {n u : ℕ}
    (hcount : 2 ≤ {x : ℕ | n ^ 2 < x ∧ x < (n + 1) ^ 2 ∧ IsPerfectPower x ∧ x ≠ u}.ncard) :
    ∃ b j : ℕ, 0 < b ∧ 5 ≤ j ∧ n ^ 2 < b ^ j ∧ b ^ j < (n + 1) ^ 2 ∧ u ≠ b ^ j := by
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    (Set.one_lt_ncard_iff_nontrivial_and_finite.mp hcount).1
  obtain ⟨xlo, xhi, xpow, xne⟩ := hx
  obtain ⟨ylo, yhi, ypow, yne⟩ := hy
  obtain ⟨i, a, hip, hi, ha, rfl⟩ :=
    OMA.R_oeis_a117896_R1.interval_prime_power xlo xhi xpow
  obtain ⟨j, b, hjp, hj, hb, rfl⟩ :=
    OMA.R_oeis_a117896_R1.interval_prime_power ylo yhi ypow
  by_cases hi5 : 5 ≤ i
  · exact ⟨a, i, by omega, hi5, xlo, xhi, xne.symm⟩
  by_cases hj5 : 5 ≤ j
  · exact ⟨b, j, by omega, hj5, ylo, yhi, yne.symm⟩
  have hi4 : i ≠ 4 := by intro e; rw [e] at hip; norm_num at hip
  have hj4 : j ≠ 4 := by intro e; rw [e] at hjp; norm_num at hjp
  have ei : i = 3 := by omega
  have ej : j = 3 := by omega
  subst i
  subst j
  exfalso
  apply hxy
  rcases le_total a b with h | h
  · rw [OMA.R_oeis_a117896_R1.exponent_unique (by decide) (by omega) xlo yhi h]
  · rw [OMA.R_oeis_a117896_R1.exponent_unique (by decide) (by omega) ylo xhi h]

theorem main : H1 → H2 → OMA.R_oeis_a117896_R1.H2 := by
  rintro ⟨C, abc⟩ norm
  apply (Set.finite_Iic (C ^ 5 * 2 ^ 48)).subset
  rintro n ⟨p, a, _, hp, ha, alo, ahi, hcount⟩
  obtain ⟨b, j, hb, hj, blo, bhi, hne⟩ := second_power hcount
  have bound := pair_bound abc norm (by omega : 0 < a) hb (by omega : 10 ≤ p) hj alo ahi blo bhi hne
  exact Set.mem_Iic.mpr ((show n ≤ n ^ 2 by nlinarith).trans bound)

end OMA.R_oeis_a117896_R1_H2_R1

