import OMAReductions.R_oeis_a220951_R1
import Mathlib

/-!
# Finite orbit tables for the minus-five and plus-one branch

The root statement is by @btodder. The Fermat-index reduction and
particular covering progressions appear in the sibling H3 reductions
R1, R3 and R4 and desk note 1128895. Here each odd prime has a bounded
table. Its lower hits are empty, a singleton, or an arithmetic ray.
Its upper hits are empty or a singleton. Integer logarithms cut out
the hits at which the prime equals the number itself.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_oeis_a220951_R1_H3_R2

open Function

/-- Eventual coverage by odd-prime tables, with two properness cutoffs. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ j ≥ N, ∃ p : ℕ, p.Prime ∧ 2 < p ∧
    let f : ZMod p → ZMod p := fun x => x ^ 2
    (Nat.log 2 (Nat.log 2 (p + 5)) < j ∧
      (∃ h < p, f^[h] 2 = 5 ∧ (∀ i < h, f^[i] 2 ≠ 5) ∧
        ∃ d ≤ p, (∀ t ≤ p, f^[t] 5 = 5 ↔ d ∣ t) ∧ h ≤ j ∧ d ∣ j - h)) ∨
    (Nat.log 2 (Nat.log 2 (p - 1)) < j ∧ j < p ∧ f^[j] 2 = -1)

/-- A first hit and a return table of length at most the state count
describe all the hits. The return parameter is zero when no positive
return exists, so divisibility by it permits only a zero difference. -/
def H2 : Prop :=
  ∀ (α : Type) [Fintype α] (f : α → α) (x y : α) (j : ℕ),
    f^[j] x = y ↔
    ∃ h < Fintype.card α, f^[h] x = y ∧ (∀ i < h, f^[i] x ≠ y) ∧
      ∃ d ≤ Fintype.card α, (∀ t ≤ Fintype.card α, f^[t] y = y ↔ d ∣ t) ∧
        h ≤ j ∧ d ∣ j - h

theorem iter_value (p j : ℕ) :
    (fun x : ZMod p => x ^ 2)^[j] 2 = ((2 ^ (2 ^ j) : ℕ) : ZMod p) := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [iterate_succ_apply', ih, pow_succ 2 j, pow_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem upper_unique {p i j : ℕ} (hp : 2 < p)
    (hi : (fun x : ZMod p => x ^ 2)^[i] 2 = -1)
    (hj : (fun x : ZMod p => x ^ 2)^[j] 2 = -1) (le : i ≤ j) : i = j := by
  let f : ZMod p → ZMod p := fun x => x ^ 2
  change f^[i] 2 = -1 at hi
  have stay (k : ℕ) : f^[k] 1 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', ih]; simp [f]
  have once : f^[i + 1] 2 = 1 := by rw [iterate_succ_apply', hi]; norm_num [f]
  let _ : Fact (2 < p) := ⟨hp⟩
  by_contra ne
  apply ZMod.neg_one_ne_one (n := p)
  calc
    (-1 : ZMod p) = f^[j] 2 := hj.symm
    _ = f^[j - (i + 1) + (i + 1)] 2 := by rw [Nat.sub_add_cancel (by omega : i + 1 ≤ j)]
    _ = 1 := by rw [iterate_add_apply, once, stay]

theorem double_log {u j : ℕ} (hu : 2 ≤ u) :
    Nat.log 2 (Nat.log 2 u) < j ↔ u < 2 ^ 2 ^ j := by
  rw [Nat.log_lt_iff_lt_pow Nat.one_lt_two (Nat.log_pos Nat.one_lt_two hu).ne',
      Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega : u ≠ 0)]

theorem large_value {j : ℕ} (hj : 2 ≤ j) : 16 ≤ 2 ^ 2 ^ j := by
  change 2 ^ 2 ^ 2 ≤ (2 : ℕ) ^ 2 ^ j
  exact Nat.pow_le_pow_right Nat.zero_lt_two (Nat.pow_le_pow_right Nat.zero_lt_two hj)

/-- Each table is equivalent to a proper-divisor test. -/
theorem prime_hit (table : H2) (p j : ℕ) (hp : 2 < p) (hj : 2 ≤ j) :
    let f : ZMod p → ZMod p := fun x => x ^ 2
    ((Nat.log 2 (Nat.log 2 (p + 5)) < j ∧
      (∃ h < p, f^[h] 2 = 5 ∧ (∀ i < h, f^[i] 2 ≠ 5) ∧
        ∃ d ≤ p, (∀ t ≤ p, f^[t] 5 = 5 ↔ d ∣ t) ∧ h ≤ j ∧ d ∣ j - h)) ∨
    (Nat.log 2 (Nat.log 2 (p - 1)) < j ∧ j < p ∧ f^[j] 2 = -1)) ↔
    (p < 2 ^ 2 ^ j - 5 ∧ p ∣ 2 ^ 2 ^ j - 5) ∨ (p < 2 ^ 2 ^ j + 1 ∧ p ∣ 2 ^ 2 ^ j + 1) := by
  intro f
  let _ : NeZero p := ⟨by omega⟩
  have large := large_value hj
  have lower := table (ZMod p) f 2 5 j
  have upper := table (ZMod p) f 2 (-1) j
  rw [ZMod.card] at lower upper
  have unique (h : f^[j] 2 = -1) : j < p := by
    obtain ⟨i, ip, hi, _, _, _, _, le, _⟩ := upper.mp h
    exact (upper_unique hp hi h le) ▸ ip
  have val : f^[j] 2 = ((2 ^ 2 ^ j : ℕ) : ZMod p) := iter_value p j
  have dv1 : p ∣ 2 ^ 2 ^ j - 5 ↔ f^[j] 2 = 5 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega : 5 ≤ 2 ^ 2 ^ j),
        sub_eq_zero, val, Nat.cast_ofNat]
  have dv2 : p ∣ 2 ^ 2 ^ j + 1 ↔ f^[j] 2 = -1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, ← eq_neg_iff_add_eq_zero, val]
  have l : p + 5 < 2 ^ 2 ^ j ↔ p < 2 ^ 2 ^ j - 5 := by omega
  have u : p - 1 < 2 ^ 2 ^ j ↔ p < 2 ^ 2 ^ j + 1 := by omega
  rw [double_log (by omega : 2 ≤ p + 5), double_log (by omega : 2 ≤ p - 1),
    ← lower, dv1, dv2, l, u, and_iff_right_of_imp unique]

theorem factor {u : ℕ} (h : 2 ≤ u) (odd : ¬2 ∣ u) :
    ¬u.Prime ↔ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p < u ∧ p ∣ u := by
  constructor
  · intro np
    have pr := Nat.minFac_prime (by omega : u ≠ 1)
    have dv := Nat.minFac_dvd u
    have ne : u.minFac ≠ 2 := by intro e; rw [e] at dv; exact odd dv
    exact ⟨_, pr, lt_of_le_of_ne pr.two_le ne.symm, (Nat.not_prime_iff_minFac_lt h).mp np, dv⟩
  · rintro ⟨p, _, lt, lt', dv⟩
    exact Nat.not_prime_of_dvd_of_ne dv (by omega) lt'.ne

theorem obstruction (table : H2) (j : ℕ) (hj : 2 ≤ j) :
    (∃ p : ℕ, p.Prime ∧ 2 < p ∧
    let f : ZMod p → ZMod p := fun x => x ^ 2
    (Nat.log 2 (Nat.log 2 (p + 5)) < j ∧
      (∃ h < p, f^[h] 2 = 5 ∧ (∀ i < h, f^[i] 2 ≠ 5) ∧
        ∃ d ≤ p, (∀ t ≤ p, f^[t] 5 = 5 ↔ d ∣ t) ∧ h ≤ j ∧ d ∣ j - h)) ∨
    (Nat.log 2 (Nat.log 2 (p - 1)) < j ∧ j < p ∧ f^[j] 2 = -1)) ↔
    ¬((2 ^ 2 ^ j - 5).Prime ∧ (2 ^ 2 ^ j + 1).Prime) := by
  have large := large_value hj
  have even : 2 ∣ 2 ^ 2 ^ j := dvd_pow_self 2 (by positivity)
  rw [not_and_or, factor (by omega : 2 ≤ 2 ^ 2 ^ j - 5) (by omega),
    factor (by omega : 2 ≤ 2 ^ 2 ^ j + 1) (by omega)]
  constructor
  · rintro ⟨p, pr, hp, hit⟩
    rcases (prime_hit table p j hp hj).mp hit with h | h
    · exact Or.inl ⟨p, pr, hp, h⟩
    · exact Or.inr ⟨p, pr, hp, h⟩
  · rintro (⟨p, pr, hp, h⟩ | ⟨p, pr, hp, h⟩)
    · exact ⟨p, pr, hp, (prime_hit table p j hp hj).mpr (Or.inl h)⟩
    · exact ⟨p, pr, hp, (prime_hit table p j hp hj).mpr (Or.inr h)⟩

/-- The parent finiteness assertion also implies eventual coverage. -/
theorem necessary (table : H2) (fin : OMA.R_oeis_a220951_R1.H3) : H1 := by
  unfold OMA.R_oeis_a220951_R1.H3 at fin
  obtain ⟨N, hN⟩ := fin.bddAbove
  refine ⟨max N 2, fun j hj => ?_⟩
  apply (obstruction table j (by omega)).mpr
  intro pair
  have d : 4 ∣ (2 : ℕ) ^ j := pow_dvd_pow 2 (show 2 ≤ j by omega)
  have res : 2 ^ j % 12 = 0 ∨ 2 ^ j % 12 = 4 ∨ 2 ^ j % 12 = 8 := by omega
  have le : 2 ^ j ≤ N := hN (a := 2 ^ j) ⟨res, pair⟩
  have bigger (k : ℕ) : k < 2 ^ k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have := bigger j
  omega

theorem main : H1 → H2 → OMA.R_oeis_a220951_R1.H3 := by
  rintro ⟨N, cover⟩ table
  refine (Set.finite_le_nat (2 ^ (max N 2))).subset ?_
  intro k hk
  obtain ⟨_, lo, hi⟩ := hk
  change k ≤ 2 ^ (max N 2)
  by_cases zero : k = 0
  · exact zero.le.trans (Nat.zero_le _)
  obtain ⟨j, rfl⟩ := Nat.pow_of_pow_add_prime Nat.one_lt_two zero hi
  by_cases late : max N 2 ≤ j
  · exact ((obstruction table j (by omega)).mp (cover j (by omega)) ⟨lo, hi⟩).elim
  exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)

end OMA.R_oeis_a220951_R1_H3_R2

