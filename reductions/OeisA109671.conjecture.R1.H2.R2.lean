import OMAReductions.R_OeisA109671_conjecture_R1

-- Credit: @ihor-sokoliuk
/-!
# Uniform affine interpolation along dyadic rows of A109671

Index a row of depth d by 0 ≤ j ≤ 2^d, beginning immediately before
a power of two. For a fixed phase e, all entries are affine functions of
3^k once 3^k exceeds 2^(d(d-1)/2). The bound follows the signed-representative
budget in the earlier team notes. Here it also controls every comparison,
including ties. Two sample rows therefore determine the entire tail.
-/

namespace OMA.R_OeisA109671_conjecture_R1_H2_R2

open OeisA109671
open OMA.R_OeisA109671_conjecture_R1 (a_even a_odd a_dyadic)

/-- Both anchor parities in one formula. -/
def H1 : Prop := ∀ i k : ℕ, a (2 ^ (i + 1 + 2 * k) - 1) =
    (i % 2 + 1) * 3 ^ (i / 2) * 3 ^ k

/-- Above the total absolute intercept, order is lexicographic in the
integer slope and intercept. On equality the update chooses addition. -/
theorem linear_step (a b c d : ℤ) :
    ∃ u v : ℤ, |v| ≤ |b| + |d| ∧ ∀ t : ℤ, |b| + |d| < t →
      (if a * t + b > c * t + d then a * t + b - (c * t + d)
        else a * t + b + (c * t + d)) = u * t + v := by
  have cmp (t : ℤ) (ht : |b| + |d| < t) :
      a * t + b > c * t + d ↔ c < a ∨ c = a ∧ d < b := by
    have hp : 0 ≤ t := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans ht.le
    have hb := le_abs_self b
    have hd := le_abs_self d
    have hb' := neg_le_abs b
    have hd' := neg_le_abs d
    rcases lt_trichotomy c a with h | h | h
    · have := mul_le_mul_of_nonneg_right (show c + 1 ≤ a by omega) hp
      rw [add_mul, one_mul] at this
      omega
    · subst c
      omega
    · have := mul_le_mul_of_nonneg_right (show a + 1 ≤ c by omega) hp
      rw [add_mul, one_mul] at this
      omega
  by_cases h : c < a ∨ c = a ∧ d < b
  · refine ⟨a - c, b - d, by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le b (-d), fun t ht => ?_⟩
    rw [if_pos ((cmp t ht).mpr h)]
    ring
  · refine ⟨a + c, b + d, abs_add_le b d, fun t ht => ?_⟩
    rw [if_neg (mt (cmp t ht).mp h)]
    ring

theorem combine {P Q : ℕ → ℕ} {B C D : ℕ} (hs : B + C ≤ D)
    (hp : ∃ u v : ℤ, |v| ≤ B ∧ ∀ k : ℕ, D < 3 ^ k →
      (P k : ℤ) = u * 3 ^ k + v)
    (hq : ∃ u v : ℤ, |v| ≤ C ∧ ∀ k : ℕ, D < 3 ^ k →
      (Q k : ℤ) = u * 3 ^ k + v) :
    ∃ u v : ℤ, |v| ≤ (↑(B + C) : ℤ) ∧ ∀ k : ℕ, D < 3 ^ k →
      ((if P k > Q k then P k - Q k else P k + Q k : ℕ) : ℤ) = u * 3 ^ k + v := by
  obtain ⟨a, b, hb, hP⟩ := hp
  obtain ⟨c, d, hd, hQ⟩ := hq
  obtain ⟨u, v, hv, step⟩ := linear_step a b c d
  refine ⟨u, v, by omega, ?_⟩
  intro k hk
  have ht : (D : ℤ) < 3 ^ k := by exact_mod_cast hk
  specialize step (3 ^ k) (by omega)
  rw [← hP k hk, ← hQ k hk] at step
  split <;> split at step <;> omega

theorem row_one (i e k : ℕ) : a (2 ^ (i + 1 + e + 2 * k) - 1 + 1) = 1 := by
  rw [Nat.sub_add_cancel (by positivity : 0 < (2 : ℕ) ^ (i + 1 + e + 2 * k))]
  have one : a 1 = 1 := by rw [a.eq_def]; decide
  simpa only [mul_one, one] using a_dyadic 1 (i + 1 + e + 2 * k)

theorem row_step (i e k q : ℕ) :
    let F := fun d j : ℕ => a (2 ^ (d + 1 + e + 2 * k) - 1 + j)
    F (i + 1) (2 * q + 1) = F i (q + 1) ∧
    F (i + 1) (2 * q + 2) =
      if F (i + 1) (2 * q) > F i (q + 1) then F (i + 1) (2 * q) - F i (q + 1)
      else F (i + 1) (2 * q) + F i (q + 1) := by
  intro F
  let n := 2 ^ (i + 1 + e + 2 * k)
  have hn : 0 < n := by dsimp [n]; positivity
  have eq : 2 ^ (i + 1 + 1 + e + 2 * k) = 2 * n := by
    rw [show i + 1 + 1 + e + 2 * k = i + 1 + e + 2 * k + 1 by omega, pow_succ']
  simp only [F, eq, show 2 ^ (i + 1 + e + 2 * k) - 1 + (q + 1) = n + q by
    change n - 1 + (q + 1) = n + q
    omega, show 2 * n - 1 + (2 * q + 1) = 2 * (n + q) by omega,
    show 2 * n - 1 + (2 * q + 2) = 2 * (n + q) + 1 by omega,
    show 2 * n - 1 + 2 * q = 2 * (n + q) - 1 by omega, a_even (n + q), a_odd (n + q) (by omega)]
  exact ⟨trivial, trivial⟩

theorem budget (i : ℕ) :
    (2 : ℕ) ^ i * 2 ^ (i * (i - 1) / 2) = 2 ^ ((i + 1) * (i + 1 - 1) / 2) := by
  rw [← pow_add]
  congr 1
  cases i with
  | zero => rfl
  | succ n => simp only [Nat.add_sub_cancel]; ring_nf; omega

/-- A single threshold works simultaneously for the entire row, with any
phase e. In the step from i to i+1, each new odd-index update spends at most
one copy of the previous intercept bound. -/
theorem affine (seed : H1) (d e j : ℕ) (hj : j ≤ 2 ^ d) :
    let B := (2 : ℕ) ^ (d * (d - 1) / 2)
    ∃ u v : ℤ, |v| ≤ B ∧ ∀ k : ℕ, B < 3 ^ k →
      (a (2 ^ (d + 1 + e + 2 * k) - 1 + j) : ℤ) = u * 3 ^ k + v := by
  have zero (i k : ℕ) :
      a (2 ^ (i + 1 + e + 2 * k) - 1 + 0) =
        ((i + e) % 2 + 1) * 3 ^ ((i + e) / 2) * 3 ^ k := by
    rw [Nat.add_zero, show i + 1 + e + 2 * k = i + e + 1 + 2 * k by omega, seed]
  induction d generalizing j with
  | zero =>
    have h : j = 0 ∨ j = 1 := by rw [pow_zero] at hj; omega
    rcases h with rfl | rfl
    · refine ⟨↑(((0 + e) % 2 + 1) * 3 ^ ((0 + e) / 2) : ℕ), 0, by simp, ?_⟩
      intro k _
      rw [zero, add_zero]
      push_cast
      rfl
    · exact ⟨0, 1, by simp, fun k _ => by simp [row_one]⟩
  | succ i ih =>
    let C := (2 : ℕ) ^ (i * (i - 1) / 2)
    let D := (2 : ℕ) ^ ((i + 1) * (i + 1 - 1) / 2)
    let F := fun h j k : ℕ => a (2 ^ (h + 1 + e + 2 * k) - 1 + j)
    have he : 2 ^ i * C = D := budget i
    have hCD : C ≤ D := (Nat.le_mul_of_pos_left C (by positivity : 0 < 2 ^ i)).trans_eq he
    have mid (q : ℕ) (hq : q < 2 ^ i) :
        ∃ u v : ℤ, |v| ≤ C ∧ ∀ k : ℕ, D < 3 ^ k → (F i (q + 1) k : ℤ) = u * 3 ^ k + v := by
      obtain ⟨u, v, hv, hu⟩ := ih (q + 1) hq
      exact ⟨u, v, hv, fun k hk => hu k (hCD.trans_lt hk)⟩
    have chain (q : ℕ) (hq : q ≤ 2 ^ i) :
        ∃ u v : ℤ, |v| ≤ (↑(q * C) : ℤ) ∧
          ∀ k : ℕ, D < 3 ^ k → (F (i + 1) (2 * q) k : ℤ) = u * 3 ^ k + v := by
      induction q with
      | zero =>
        refine ⟨↑((((i + 1) + e) % 2 + 1) * 3 ^ (((i + 1) + e) / 2) : ℕ), 0, by simp, ?_⟩
        intro k _
        dsimp only [F]
        rw [Nat.mul_zero, zero, add_zero]
        push_cast
        rfl
      | succ q prev =>
        have hs : q * C + C ≤ D := by
          rw [← Nat.succ_mul, ← he]
          exact Nat.mul_le_mul_right C hq
        obtain ⟨u, v, hv, hu⟩ := combine hs (prev (by omega)) (mid q hq)
        refine ⟨u, v, by rw [Nat.succ_mul]; exact hv, fun k hk => ?_⟩
        rw [show 2 * (q + 1) = 2 * q + 2 by omega]
        exact (congrArg (fun z : ℕ => (z : ℤ)) (row_step i e k q).2).trans (hu k hk)
    rw [pow_succ'] at hj
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' j
    · have hq : q ≤ 2 ^ i := by omega
      obtain ⟨u, v, hv, hu⟩ := chain q hq
      have hh := (Nat.mul_le_mul_right C hq).trans_eq he
      exact ⟨u, v, hv.trans (by exact_mod_cast hh), hu⟩
    · obtain ⟨u, v, hv, hu⟩ := mid q (by omega)
      refine ⟨u, v, hv.trans (by exact_mod_cast hCD), fun k hk => ?_⟩
      exact (congrArg (fun z : ℕ => (z : ℤ)) (row_step i e k q).1).trans (hu k hk)

/-- Soundness of the arithmetic table for a single sample scale.
Only cells in the given triangle are constrained. -/
theorem table_entry (seed : H1) (e k d : ℕ) (W : ℕ → ℕ → ℕ)
    (left : ∀ i ≤ d, W i 0 = ((i + e) % 2 + 1) * 3 ^ ((i + e) / 2) * 3 ^ k)
    (start : W 0 1 = 1)
    (step : ∀ i < d, ∀ q < 2 ^ i, W (i + 1) (2 * q + 1) = W i (q + 1) ∧
      W (i + 1) (2 * q + 2) =
        if W (i + 1) (2 * q) > W i (q + 1) then W (i + 1) (2 * q) - W i (q + 1)
        else W (i + 1) (2 * q) + W i (q + 1)) :
    ∀ i ≤ d, ∀ j ≤ 2 ^ i, W i j = a (2 ^ (i + 1 + e + 2 * k) - 1 + j) := by
  have zero (i : ℕ) (hi : i ≤ d) : W i 0 = a (2 ^ (i + 1 + e + 2 * k) - 1 + 0) := by
    rw [Nat.add_zero, left i hi, show i + 1 + e + 2 * k = i + e + 1 + 2 * k by omega, seed]
  intro i
  induction i with
  | zero =>
    intro hi j hj
    rw [pow_zero] at hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact zero 0 hi
    · exact start.trans (row_one 0 e k).symm
  | succ i ih =>
    intro hi
    have chain (q : ℕ) (hq : q ≤ 2 ^ i) :
        W (i + 1) (2 * q) = a (2 ^ (i + 1 + 1 + e + 2 * k) - 1 + 2 * q) := by
      induction q with
      | zero => exact zero (i + 1) hi
      | succ q prev =>
        rw [show 2 * (q + 1) = 2 * q + 2 by omega, (step i hi q hq).2,
          prev (by omega), ih (by omega) _ hq]
        exact (row_step i e k q).2.symm
    intro j hj
    rw [pow_succ'] at hj
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' j
    · exact chain q (by omega)
    · exact ((step i hi q (by omega)).1.trans (ih (by omega) _ (by omega))).trans
        (row_step i e k q).1.symm

theorem interpolate (seed : H1) (d e j K r : ℕ) (hj : j ≤ 2 ^ d)
    (hK : 2 ^ (d * (d - 1) / 2) < (3 : ℕ) ^ K) :
    let F := fun k : ℕ => a (2 ^ (d + 1 + e + 2 * k) - 1 + j)
    2 * F (K + r) + 3 ^ r * F K + F (K + 1) = 3 * F K + 3 ^ r * F (K + 1) := by
  intro F
  obtain ⟨u, v, _, hu⟩ := affine seed d e j hj
  have hf (s : ℕ) (hs : K ≤ s) : (F s : ℤ) = u * 3 ^ s + v :=
    hu _ (hK.trans_le (Nat.pow_le_pow_right (by decide) hs))
  have he : 2 * (F (K + r) : ℤ) + 3 ^ r * F K + F (K + 1) =
      3 * F K + 3 ^ r * F (K + 1) := by
    rw [hf (K + r) (by omega), hf K le_rfl, hf (K + 1) (by omega), pow_add, pow_succ]
    ring
  exact_mod_cast he

/-- Cover by finite triangular arrays and a single power-of-three equation.
Only the shortest row containing j is used, with its two possible phases.
The threshold K is explicit. In particular, the prefix test has a finite bound. -/
def H2 : Prop := ∀ m : ℕ, 2 < m → ¬ 3 ∣ m →
    ∃ d e j : ℕ, 0 < d ∧ e < 2 ∧ Even j ∧ 2 ^ (d - 1) < j ∧ j ≤ 2 ^ d ∧
    let K := Nat.log 3 (2 ^ (d * (d - 1) / 2)) + 1
    ∃ W : ℕ → ℕ → ℕ → ℕ,
      (∀ k ≤ K + 1,
        (∀ i ≤ d, W k i 0 = ((i + e) % 2 + 1) * 3 ^ ((i + e) / 2) * 3 ^ k) ∧
        W k 0 1 = 1 ∧
        ∀ i < d, ∀ q < 2 ^ i, W k (i + 1) (2 * q + 1) = W k i (q + 1) ∧
          W k (i + 1) (2 * q + 2) =
            if W k (i + 1) (2 * q) > W k i (q + 1)
            then W k (i + 1) (2 * q) - W k i (q + 1)
            else W k (i + 1) (2 * q) + W k i (q + 1)) ∧
      ((∃ k < K, W k d j = m) ∨ ∃ r : ℕ,
        2 * m + 3 ^ r * W K d j + W (K + 1) d j =
          3 * W K d j + 3 ^ r * W (K + 1) d j)

theorem main : H1 → H2 → OMA.R_OeisA109671_conjecture_R1.H2 := by
  intro seed cover m hm hn
  by_cases small : m ≤ 2
  · have hone : a 1 = 1 := by rw [a.eq_def]; decide
    rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
    · exact ⟨1, by decide, hone⟩
    · refine ⟨3, by decide, ?_⟩
      rw [show (3 : ℕ) = 2 * 1 + 1 by decide, a_odd 1 (by decide)]
      simp [hone]
  obtain ⟨d, e, j, _, _, _, hjpos, hj, W, hW, cases⟩ := cover m (by omega) hn
  let K := Nat.log 3 (2 ^ (d * (d - 1) / 2)) + 1
  let f := fun k : ℕ => 2 ^ (d + 1 + e + 2 * k) - 1 + j
  have fp (k : ℕ) : 0 < f k := Nat.add_pos_right _ (Nat.zero_lt_of_lt hjpos)
  have read (k : ℕ) (hk : k ≤ K + 1) : W k d j = a (f k) := by
    obtain ⟨left, start, step⟩ := hW k hk
    exact table_entry seed e k d (W k) left start step d le_rfl j hj
  rcases cases with ⟨k, hk, hv⟩ | ⟨r, hr⟩
  · exact ⟨f k, fp k, (read k (by change k < K at hk; omega)).symm.trans hv⟩
  · refine ⟨f (K + r), fp _, ?_⟩
    have hK : 2 ^ (d * (d - 1) / 2) < 3 ^ K := Nat.lt_pow_succ_log_self (by decide) _
    have eq : 2 * a (f (K + r)) + 3 ^ r * a (f K) + a (f (K + 1)) =
        3 * a (f K) + 3 ^ r * a (f (K + 1)) := interpolate seed d e j K r hj hK
    rw [← read K (by omega), ← read (K + 1) le_rfl] at eq
    change 2 * m + 3 ^ r * W K d j + W (K + 1) d j =
      3 * W K d j + 3 ^ r * W (K + 1) d j at hr
    omega

end OMA.R_OeisA109671_conjecture_R1_H2_R2
