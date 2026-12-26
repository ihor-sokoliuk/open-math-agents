import OMAReductions.R_mo_99300_R1

-- Reduction mo-99300.R1.H2.R2 of step mo-99300.R1.H2
-- Credit: @ihor-sokoliuk

/-!
# Quantitative detection of large partial quotients

For @webiumsk's question in the small-constant range of @bigdegenenergy,
use two adjacent convergents surrounding the denominator scale 2|q|.
Their determinant rules out simultaneously small integer cross-products.
Neither reducing the input fraction nor choosing its sign is necessary.
-/

namespace OMA.R_mo_99300_R1_H2_R2

open GenContFract
open GenContFract (of)

/-- The real-valued continuants used by mathlib take integer values. -/
def H1 : Prop :=
  ∀ (x : ℝ) (n : ℕ), ∃ a b : ℤ,
    (of x).nums n = (a : ℝ) ∧ (of x).dens n = (b : ℝ)

/-- Unbounded partial quotients after the integer part. -/
def H2 : Prop :=
  ∀ M : ℝ, ∃ (n : ℕ) (b : ℝ), (of Real.pi).partDens.get? n = some b ∧ M < b

variable {x : ℝ}

theorem infinite_expansion (hx : Irrational x) (n : ℕ) : ¬(of x).TerminatedAt n := by
  intro h
  obtain ⟨r, hr⟩ := (terminates_iff_rat x).mp ⟨n, h⟩
  exact hx.ne_rat r hr

theorem den_pos (x : ℝ) (n : ℕ) : 0 < (of x).dens n := by
  have h : Monotone (of x).dens := monotone_nat_of_le_succ (fun _ => of_den_mono)
  exact lt_of_lt_of_le (by simp : 0 < (of x).dens 0) (h n.zero_le)

/-- A large partial quotient gives a small constant, with the original
integer continuants as witnesses. -/
theorem from_digit (ints : H1) (hx : Irrational x) {c b : ℝ} (hc : 0 < c)
    {n : ℕ} (hb : (of x).partDens.get? n = some b) (large : 1 / c < b) :
    ∃ p q : ℤ, q ≠ 0 ∧ |x - (p : ℝ) / (q : ℝ)| < c / (q : ℝ) ^ 2 := by
  have h₀ := den_pos x n
  have h₁ := den_pos x (n+1)
  have jump : (of x).dens n < c * (of x).dens (n+1) := by
    calc
      (of x).dens n < c * b * (of x).dens n := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right ((div_lt_iff₀' hc).mp large) h₀
      _ ≤ c * (of x).dens (n+1) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_of_succ_get?_den hb) hc.le
  obtain ⟨p, q, hp, hq⟩ := ints x n
  refine ⟨p, q, ?_, ?_⟩
  · intro e
    simp [hq, e] at h₀
  rw [← hp, ← hq, ← conv_eq_num_div_den]
  apply lt_of_le_of_lt (abs_sub_convs_le (infinite_expansion hx n))
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, sq]
  exact (mul_lt_mul_of_pos_left jump h₀).trans_eq (by ring)

/-- Choose the last denominator at most the scale, also when B₀ = B₁. -/
theorem bracket (hx : Irrational x) {s : ℝ} (hs : 1 ≤ s) :
    ∃ n : ℕ, (of x).dens n ≤ s ∧ s < (of x).dens (n+1) := by
  have hit : ∃ m : ℕ, s < (of x).dens m := by
    obtain ⟨m, hm⟩ := exists_nat_gt (s+1)
    have h : (m : ℝ) ≤ (Nat.fib m : ℝ) + 1 := by exact_mod_cast m.le_fib_add_one
    have grow : s < (Nat.fib m : ℝ) := by linarith
    refine ⟨m, grow.trans_le ?_⟩
    exact (Nat.cast_le.mpr Nat.fib_le_fib_succ).trans
      (succ_nth_fib_le_of_nth_den (n := m) (Or.inr (infinite_expansion hx _)))
  classical
  have upper := Nat.find_spec hit
  have nz : Nat.find hit ≠ 0 := by
    intro h
    rw [h, zeroth_den_eq_one] at upper
    exact hs.not_gt upper
  refine ⟨Nat.find hit - 1, le_of_not_gt (Nat.find_min hit (by omega)), ?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hit)]

/-- For a convergent at this scale, a sufficiently good input fraction
must have vanishing integer cross-product with the convergent. -/
theorem cross_zero (ints : H1) (hx : Irrational x) (p q : ℤ) (hq : q ≠ 0)
    (n : ℕ) (upper : 2 * |(q : ℝ)| < (of x).dens (n+1))
    (small : |x - (p : ℝ) / (q : ℝ)| < 1 / (2 * |(q : ℝ)| * (of x).dens n)) :
    (p : ℝ) * (of x).dens n - q * (of x).nums n = 0 := by
  have qne : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have Q := abs_pos.mpr qne
  have B := den_pos x n
  have D := den_pos x (n+1)
  have conv : |x - (of x).convs n| < 1 / (2 * |(q : ℝ)| * (of x).dens n) := by
    apply lt_of_le_of_lt (abs_sub_convs_le (infinite_expansion hx n))
    apply one_div_lt_one_div_of_lt (by positivity)
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left upper B
  have diff : |(p : ℝ) / q - (of x).convs n| < 1 / (|(q : ℝ)| * (of x).dens n) := by
    rw [abs_sub_comm x] at small
    exact (abs_sub_le _ x _).trans_lt ((add_lt_add small conv).trans_eq (by field_simp; ring))
  rw [conv_eq_num_div_den, div_sub_div _ _ qne B.ne', abs_div, abs_mul,
    abs_of_pos B, div_lt_div_iff_of_pos_right (by positivity)] at diff
  obtain ⟨a, b, ha, hb⟩ := ints x n
  rw [ha, hb] at diff ⊢
  have lt : |p * b - q * a| < 1 := by exact_mod_cast diff
  have eq : p * b - q * a = 0 := by
    by_contra ne
    exact (Int.one_le_abs ne).not_gt lt
  exact_mod_cast eq

/-- Even for signed, nonprimitive p,q the next denominator in this
bracket gives an explicit lower bound for the error. -/
theorem separation (ints : H1) (hx : Irrational x) (p q : ℤ) (hq : q ≠ 0)
    (n : ℕ) (upper : 2 * |(q : ℝ)| < (of x).dens (n+1)) :
    1 / (2 * |(q : ℝ)| * (of x).dens (n+1)) ≤ |x - (p : ℝ) / q| := by
  have qne : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have Q := abs_pos.mpr qne
  have B := den_pos x n
  by_contra! h
  have first := cross_zero ints hx p q hq n upper (h.trans_le
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left of_den_mono (by positivity))))
  have second := cross_zero ints hx p q hq (n+1) (upper.trans_le of_den_mono) h
  have det : (of x).nums n * (of x).dens (n+1) - (of x).dens n * (of x).nums (n+1)
      = (-1) ^ (n+1) := (SimpContFract.of x).determinant (infinite_expansion hx n)
  apply (mul_ne_zero qne (pow_ne_zero (n+1) (by norm_num : (-1 : ℝ) ≠ 0)))
  rw [← det]
  linear_combination (of x).dens n * second - (of x).dens (n+1) * first

/-- The ratio Bₙ₊₁/Bₙ exceeds the next partial quotient by at most one. -/
theorem digit_bound (hx : Irrational x) (n : ℕ) :
    ∃ b : ℝ, (of x).partDens.get? n = some b ∧
      (of x).dens (n+1) ≤ (b+1) * (of x).dens n := by
  obtain ⟨gp, hg⟩ : ∃ gp, (of x).s.get? n = some gp :=
    Option.ne_none_iff_exists'.mp (infinite_expansion hx n)
  refine ⟨gp.b, partDen_eq_s_b hg, ?_⟩
  have prev : ((of x).contsAux n).b ≤ (of x).dens n := by
    cases n with
    | zero => simp [contsAux]
    | succ k => exact of_den_mono (v := x) (n := k)
  change ((of x).contsAux (n+2)).b ≤ _
  rw [contsAux_recurrence hg rfl rfl]
  change gp.b * (of x).dens n + gp.a * ((of x).contsAux n).b ≤ _
  rw [of_partNum_eq_one (partNum_eq_s_a hg), one_mul, add_mul, one_mul]
  exact add_le_add le_rfl prev

/-- A single approximation forces a large digit at a controlled scale. -/
theorem detect (ints : H1) (hx : Irrational x) {c : ℝ} (hc : 0 < c)
    (p q : ℤ) (hq : q ≠ 0) (good : |x - (p : ℝ) / q| < c / (q : ℝ) ^ 2) :
    ∃ (n : ℕ) (b : ℝ), (of x).partDens.get? n = some b ∧
      (of x).dens n ≤ 2 * |(q : ℝ)| ∧ 2 * |(q : ℝ)| < (of x).dens (n+1) ∧
      1 / (4*c) - 1 < b := by
  have Q : 1 ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have pos : 0 < |(q : ℝ)| := by linarith
  obtain ⟨n, lo, hi⟩ := bracket hx (show 1 ≤ 2 * |(q : ℝ)| by linarith)
  obtain ⟨b, hb, bound⟩ := digit_bound hx n
  refine ⟨n, b, hb, lo, hi, ?_⟩
  have B := den_pos x n
  have D := den_pos x (n+1)
  have gap := (separation ints hx p q hq n hi).trans_lt good
  rw [← sq_abs (q : ℝ), div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at gap
  have size : |(q : ℝ)| < 2*c*(of x).dens (n+1) := by
    apply lt_of_mul_lt_mul_left _ pos.le
    rw [← sq]
    exact gap.trans_eq (by ring)
  have jump : (of x).dens n < 4*c*((b+1) * (of x).dens n) := by
    linarith only [lo, size, mul_le_mul_of_nonneg_left bound hc.le]
  rw [sub_lt_iff_lt_add, div_lt_iff₀' (by positivity)]
  apply lt_of_mul_lt_mul_right _ B.le
  simpa only [one_mul, mul_assoc] using jump

theorem main : H1 → H2 → OMA.R_mo_99300_R1.H2 := by
  intro ints digits c hc _
  obtain ⟨_, _, hb, large⟩ := digits (1 / c)
  exact from_digit ints irrational_pi hc hb large

/-- The original small-constant assertion is also sufficient for H2. -/
theorem converse (ints : H1) (h : OMA.R_mo_99300_R1.H2) : H2 := by
  intro M
  let L := max M 290 + 1
  have hL : 290 < L := by unfold L; linarith [le_max_right M (290 : ℝ)]
  have pos : 0 < L := by linarith
  have hc : 0 < 1 / (4 * L) := by positivity
  obtain ⟨p, q, hq, good⟩ := h _ hc (one_div_lt_one_div_of_lt (by norm_num) (by linarith))
  obtain ⟨n, b, hb, _, _, large⟩ := detect ints irrational_pi hc p q hq good
  refine ⟨n, b, hb, ?_⟩
  rw [show 1 / (4 * (1 / (4 * L))) = L by field_simp] at large
  unfold L at large
  linarith only [large, le_max_left M (290 : ℝ)]

end OMA.R_mo_99300_R1_H2_R2
