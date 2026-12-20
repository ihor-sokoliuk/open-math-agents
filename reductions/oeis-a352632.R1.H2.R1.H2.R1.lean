import OMAReductions.R_oeis_a352632_R1_H2_R1

-- Credit: @ihor-sokoliuk
/-!
Weight each admissible modulus u by u, so its principal Fourier mode has
weight one. For every positive m = n - c⁴ - 2d⁴ the principal contribution
is bounded below using a rational upper approximation to 1/√2. Only
a one-sided estimate is needed on the remaining modes.
-/

namespace OMA.R_oeis_a352632_R1_H2_R1_H2_R1

open Finset

theorem window_iff (m u : ℕ) :
    u ∈ Ioc (m / 2).sqrt m.sqrt ↔ u ^ 2 ≤ m ∧ m < 2 * u ^ 2 := by
  rw [mem_Ioc, Nat.sqrt_lt', Nat.le_sqrt']
  omega

theorem modes (m u : ℕ) (hu : 0 < u) :
    (∑ k ∈ Ico 1 u, Real.cos (2 * Real.pi * m * k / u)) =
      (if u ∣ m then (u : ℝ) else 0) - 1 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / u)
  have hz : IsPrimitiveRoot z u := Complex.isPrimitiveRoot_exp _ hu.ne'
  have hsum : (∑ k ∈ range u, (z ^ m) ^ k) =
      if u ∣ m then (u : ℂ) else 0 := by
    by_cases hd : u ∣ m
    · simp [(hz.pow_eq_one_iff_dvd m).mpr hd, hd]
    rw [if_neg hd]
    have hne := sub_ne_zero.mpr (mt (hz.pow_eq_one_iff_dvd m).mp hd)
    have he := geom_sum_mul (z ^ m) u
    rw [← pow_mul, mul_comm m u, pow_mul, hz.pow_eq_one, one_pow, sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right hne
  have hcos (k : ℕ) : Real.cos (2 * Real.pi * m * k / u) = ((z ^ m) ^ k).re := by
    rw [← Complex.exp_ofReal_mul_I_re]
    unfold z
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    push_cast
    congr 2
    ring
  rw [sum_Ico_eq_sub _ hu]
  simp only [range_one, sum_singleton, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
  simp_rw [hcos]
  rw [← Complex.re_sum, hsum]
  split_ifs <;> simp

/-- An exact weighted count for each residual. The upper quotient cutoff
is strict, including when m is twice a square. -/
theorem weighted_count (m : ℕ) :
    (∑ u ∈ Ioc (m / 2).sqrt m.sqrt, if u ∣ m then (u : ℝ) else 0) =
      ((Ioc (m / 2).sqrt m.sqrt).card : ℝ) +
        ∑ u ∈ Ioc (m / 2).sqrt m.sqrt, ∑ k ∈ Ico 1 u, Real.cos (2 * Real.pi * m * k / u) := by
  have h (u : ℕ) (hu : u ∈ Ioc (m / 2).sqrt m.sqrt) :
      (if u ∣ m then (u : ℝ) else 0) =
      1 + ∑ k ∈ Ico 1 u, Real.cos (2 * Real.pi * m * k / u) := by
    rw [modes m u (Nat.zero_lt_of_lt (mem_Ioc.mp hu).1)]
    ring
  rw [sum_congr rfl h, sum_add_distrib]
  simp

/-- A general extraction principle for a finite collection of residuals. -/
theorem extract {ι : Type} (s : Finset ι) (r : ι → ℕ)
    (hcut : ∀ i ∈ s, 7 * ((r i).sqrt + 1) / 24 ≤ (Ioc (r i / 2).sqrt (r i).sqrt).card)
    (herr : -(∑ i ∈ s, ((7 * ((r i).sqrt + 1) / 24 : ℕ) : ℝ)) <
      ∑ i ∈ s, ∑ u ∈ Ioc (r i / 2).sqrt (r i).sqrt,
        ∑ k ∈ Ico 1 u, Real.cos (2 * Real.pi * r i * k / u)) :
    ∃ i ∈ s, ∃ u : ℕ, u ∣ r i ∧ u ^ 2 ≤ r i ∧ r i < 2 * u ^ 2 := by
  by_contra! hn
  apply herr.not_ge
  rw [← sum_neg_distrib]
  apply sum_le_sum
  intro i hi
  have hzero : (∑ u ∈ Ioc (r i / 2).sqrt (r i).sqrt,
      if u ∣ r i then (u : ℝ) else 0) = 0 := by
    apply sum_eq_zero
    intro u hu
    obtain ⟨hl,hh⟩ := (window_iff _ _).mp hu
    exact if_neg (fun hd => hh.not_ge (hn i hi u hd hl))
  rw [weighted_count] at hzero
  have hle : ((7 * ((r i).sqrt + 1) / 24 : ℕ) : ℝ) ≤ ((Ioc (r i / 2).sqrt (r i).sqrt).card : ℝ) := by
    exact_mod_cast hcut i hi
  linarith

/-- Rounding loss in the interval of admissible moduli. -/
def H1 : Prop :=
  ∀ p q m : ℕ, 0 < p → p ≤ q → q ^ 2 ≤ 2 * p ^ 2 →
    (q - p) * (m.sqrt + 1) / q ≤ (Ioc (m / 2).sqrt m.sqrt).card

/-- One-sided cancellation for the nonzero frequencies. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → n % 2 = 0 → (∀ k : ℕ, 1 < k → ¬ k ^ 4 ∣ n) →
    let t := range (n.sqrt.sqrt+1)
    let s := (t ×ˢ t).filter fun x => x.1 ^ 4 + 2 * x.2 ^ 4 < n
    let r : ℕ × ℕ → ℕ := fun x => n - (x.1 ^ 4 + 2 * x.2 ^ 4);
    -(∑ x ∈ s, ((7 * ((r x).sqrt + 1) / 24 : ℕ) : ℝ)) <
      ∑ x ∈ s, ∑ u ∈ Ioc (r x / 2).sqrt (r x).sqrt,
        ∑ k ∈ Ico 1 u, Real.cos (2 * Real.pi * r x * k / u)

theorem main : H1 → H2 → OMA.R_oeis_a352632_R1_H2_R1.H2 := by
  intro h1 h2 n hn he hf
  let t := range (n.sqrt.sqrt+1)
  let s := (t ×ˢ t).filter fun x => x.1 ^ 4 + 2 * x.2 ^ 4 < n
  let r : ℕ × ℕ → ℕ := fun x => n - (x.1 ^ 4 + 2 * x.2 ^ 4)
  have cut (x : ℕ × ℕ) (hx : x ∈ s) : x.1 ^ 4 + 2 * x.2 ^ 4 < n :=
    (mem_filter.mp hx).2
  obtain ⟨x,hx,u,hd,hl,hh⟩ := extract s r
    (fun x _ => h1 17 24 (r x) (by decide) (by decide) (by decide)) (h2 n hn he hf)
  change ∃ c d u : ℕ, c ^ 4 + 2 * d ^ 4 < n ∧
    let m := n - (c ^ 4 + 2 * d ^ 4)
    u ∣ m ∧ u ^ 2 ≤ m ∧ m < 2 * u ^ 2
  exact ⟨x.1,x.2,u,cut x hx,hd,hl,hh⟩

end OMA.R_oeis_a352632_R1_H2_R1_H2_R1
