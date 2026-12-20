import OMAReductions.R_Erdos912_erdos_912_variants_tao_R1
import Mathlib

/-!
# Compact-bin factorial moments for the Tao variant of Erdős 912

Credit: @ihor-sokoliuk

The open prime input is a family of fixed-order moment limits. The
constants are suggested by a Poisson heuristic and are not assumed
to describe actual primes anywhere outside H1. The analytic input H2
concerns just those explicit constants. The upper and lower tail
estimates and finite Bonferroni bounds require no probabilistic model.
-/

namespace OMA.R_Erdos912_erdos_912_variants_tao_R1_H2_R1

open Filter Topology

/-- The order i+1 unordered tuple count, summed over bins with
1/B ≤ j/S ≤ B. The proposed limit integrates (2/u²)^(i+1)/(i+1)!
over that compact band. This prime-distribution assertion is open. -/
def H1 : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∀ i : ℕ,
    Tendsto (fun n : ℕ =>
      let S := Real.sqrt ((n : ℝ) / Real.log n)
      let J := (Finset.Icc 1 n).filter fun j : ℕ =>
        S / B ≤ (j : ℝ) ∧ (j : ℝ) ≤ B * S
      let f (j : ℕ) := (((Finset.Icc 1 n).filter fun p =>
        p.Prime ∧ n < p ^ 2 ∧ n / p = j).card)
      (∑ j ∈ J, ((f j).choose (i + 1) : ℝ)) / S) atTop
      (𝓝 ((2 : ℝ) ^ (i + 1) * (B ^ (2 * i + 1) - (1 / B) ^ (2 * i + 1)) /
        (((i + 1).factorial : ℝ) * (2 * (i : ℝ) + 1))))

/-- A purely analytic approximation problem. The band and both
truncation orders are fixed before n tends to infinity. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 1 ≤ B ∧ 9 / B ≤ ε ∧ ∃ l : ℕ,
    let c (i : ℕ) := (2 : ℝ) ^ (i + 1) * (B ^ (2 * i + 1) - (1 / B) ^ (2 * i + 1)) /
      (((i + 1).factorial : ℝ) * (2 * (i : ℝ) + 1))
    Real.sqrt (2 * Real.pi) - ε ≤ ∑ i ∈ Finset.range (2 * l), (-1 : ℝ) ^ i * c i ∧
      ∑ i ∈ Finset.range (2 * l + 1), (-1 : ℝ) ^ i * c i ≤ Real.sqrt (2 * Real.pi) + ε

/-- Finite Bonferroni bounds for occupied bins of arbitrary sizes. -/
def H3 : Prop :=
  ∀ (J : Finset ℕ) (f : ℕ → ℕ) (l : ℕ),
    let Z (m : ℕ) := ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i *
      ∑ j ∈ J, ((f j).choose (i + 1) : ℝ)
    Z (2 * l) ≤ ((J.filter fun j => 0 < f j).card : ℝ) ∧
      ((J.filter fun j => 0 < f j).card : ℝ) ≤ Z (2 * l + 1)

/-- The one cutoff X covers both the small primes and the large quotient
tail. Eventually X ≥ sqrt n and π(X) ≤ 8S/B by Chebyshev's estimate. -/
lemma prime_tail (B : ℝ) (hb : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop,
      let S := Real.sqrt ((n : ℝ) / Real.log n)
      let X := S * Real.log n / B
      0 < S ∧ 0 < X ∧ X * (B * S) = n ∧ (n : ℝ) ≤ X ^ 2 ∧
        (Nat.primeCounting ⌊X⌋₊ : ℝ) ≤ (8 / B) * S := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le
    (by norm_num : (0 : ℝ) < 1))
  have hsqrt := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, hsqrt.eventually (eventually_ge_atTop x₀),
    hlog.eventually (eventually_ge_atTop (B ^ 2))] with n hn hs hl
  let S := Real.sqrt ((n : ℝ) / Real.log n)
  let X := S * Real.log n / B
  have hb0 : 0 < B := by linarith
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL := Real.log_pos hn1
  have hS : 0 < S := Real.sqrt_pos.mpr (div_pos hn0 hL)
  have hX : 0 < X := div_pos (mul_pos hS hL) hb0
  have eq : X * (B * S) = n := by
    calc
      _ = S ^ 2 * Real.log n := by dsimp only [X]; field_simp
      _ = _ := by rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hL.ne']
  have le : B * S ≤ X := by
    apply (le_div_iff₀ hb0).mpr
    rw [show B * S * B = S * B ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hl hS.le
  have hnX : (n : ℝ) ≤ X ^ 2 := by
    rw [sq]
    exact eq.ge.trans (mul_le_mul_of_nonneg_left le hX.le)
  have he : Real.sqrt n ≤ X := (Real.sqrt_le_iff.mpr ⟨hX.le, hnX⟩)
  have hx := hx₀ X (le_trans hs he)
  have hLL := Real.log_le_log (Real.sqrt_pos.mpr hn0) he
  rw [Real.log_sqrt hn0.le] at hLL
  refine ⟨hS, hX, eq, hnX, hx.trans ?_⟩
  apply (div_le_iff₀ (by linarith : 0 < Real.log X)).mpr
  calc
    _ ≤ 4 * X := mul_le_mul_of_nonneg_right
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]) hX.le
    _ = 8 / B * S * (Real.log n / 2) := by dsimp only [X]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLL (by positivity)

/-- Above the square-root threshold the Legendre sum consists of one term. -/
lemma legendre_one {n p : ℕ} (hpn : p ≤ n) (hsq : n < p ^ 2) :
    (∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k) = n / p := by
  have hl : Nat.log p n = 1 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by simpa using hpn) hsq
  simp [hl]

/-- A finite comparison, counting each occupied bin only once. Primes at most X
are charged directly to π(X). Other primes contribute either a central index
or a positive integer below S/B. -/
lemma compare_bins (n : ℕ) (B S X : ℝ)
    (hx : 0 < X) (he : X * (B * S) = n) (hsq : (n : ℝ) ≤ X ^ 2) :
    let J := (Finset.Icc 1 n).filter fun j : ℕ =>
      S / B ≤ (j : ℝ) ∧ (j : ℝ) ≤ B * S
    let f (j : ℕ) := (((Finset.Icc 1 n).filter fun p =>
      p.Prime ∧ n < p ^ 2 ∧ n / p = j).card)
    let E := ((Finset.Icc 1 n).filter Nat.Prime).image
      (fun p => ∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k)
    let Q := J.filter fun j => 0 < f j
    Q.card ≤ E.card ∧
      E.card ≤ Q.card + ⌊S / B⌋₊ + Nat.primeCounting ⌊X⌋₊ := by
  let J := (Finset.Icc 1 n).filter fun j : ℕ =>
      S / B ≤ (j : ℝ) ∧ (j : ℝ) ≤ B * S
  let f (j : ℕ) := (((Finset.Icc 1 n).filter fun p =>
      p.Prime ∧ n < p ^ 2 ∧ n / p = j).card)
  let g (p : ℕ) := ∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k
  let E := ((Finset.Icc 1 n).filter Nat.Prime).image g
  let Q := J.filter fun j => 0 < f j
  have sub : Q ⊆ E := by
    intro j hj
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hj).2
    obtain ⟨hi, pr, large, eq⟩ := Finset.mem_filter.mp hp
    have pn := (Finset.mem_Icc.mp hi).2
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hi, pr⟩,
      (legendre_one pn large).trans eq⟩
  have cover : E ⊆ Q ∪ Finset.Icc 1 ⌊S / B⌋₊ ∪ (Nat.primesLE ⌊X⌋₊).image g := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hi, pr⟩ := Finset.mem_filter.mp hp
    by_cases h : (p : ℝ) ≤ X
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨p, Nat.mem_primesLE.mpr ⟨Nat.le_floor h, pr⟩, rfl⟩)
    have xp : X < p := lt_of_not_ge h
    have large : n < p ^ 2 := by
      have r : (n : ℝ) < (p : ℝ) ^ 2 := hsq.trans_lt (by gcongr)
      exact_mod_cast r
    have pn := (Finset.mem_Icc.mp hi).2
    have val : g p = n / p := legendre_one pn large
    have pos : 1 ≤ n / p := Nat.div_pos pn pr.pos
    rw [val]
    apply Finset.mem_union_left
    by_cases lo : (n / p : ℕ) < S / B
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨pos, Nat.le_floor lo.le⟩)
    have upper : ((n / p : ℕ) : ℝ) ≤ B * S := by
      apply le_of_mul_le_mul_left _ hx
      rw [he, mul_comm X]
      exact (mul_le_mul_of_nonneg_left xp.le (by positivity)).trans
        (by exact_mod_cast Nat.div_mul_le_self n p)
    apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pos, Nat.div_le_self _ _⟩,
      le_of_not_gt lo, upper⟩, ?_⟩
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hi, pr, large, rfl⟩⟩
  refine ⟨Finset.card_le_card sub, ?_⟩
  have h := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have h' := h.trans (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le)
  rw [Nat.primesLE_card_eq_primeCounting, Nat.card_Icc, Nat.add_sub_cancel] at h'
  exact h'

/-- Fixed-order moment convergence suffices. The order l stays fixed
throughout the limiting argument. -/
lemma moment_bounds (sieve : H3) (S : ℕ → ℝ) (J : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ)
    (c : ℕ → ℝ)
    (hm : ∀ i : ℕ, Tendsto (fun n =>
      (∑ j ∈ J n, ((f n j).choose (i + 1) : ℝ)) / S n) atTop (𝓝 (c i)))
    (l : ℕ) (a ε : ℝ) (hε : 0 < ε)
    (low : a - ε ≤ ∑ i ∈ Finset.range (2 * l), (-1 : ℝ) ^ i * c i)
    (high : ∑ i ∈ Finset.range (2 * l + 1), (-1 : ℝ) ^ i * c i ≤ a + ε) :
    ∀ᶠ n : ℕ in atTop, 0 < S n →
      let q : ℝ := ((J n).filter fun j => 0 < f n j).card
      a - 2 * ε < q / S n ∧ q / S n < a + 2 * ε := by
  let W (n i : ℕ) := ∑ j ∈ J n, ((f n j).choose (i + 1) : ℝ)
  let Z (n m : ℕ) := ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * W n i
  have conv (m : ℕ) : Tendsto (fun n => Z n m / S n) atTop
      (𝓝 (∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * c i)) := by
    simp only [Z, Finset.sum_div, mul_div_assoc]
    exact tendsto_finsetSum _ (fun i _ => (hm i).const_mul _)
  have lower := (conv (2 * l)).eventually_const_lt (show a - 2 * ε < _ by linarith)
  have upper := (conv (2 * l + 1)).eventually_lt_const (show _ < a + 2 * ε by linarith)
  filter_upwards [lower, upper] with n hn hu
  intro hS
  obtain ⟨hl, hh⟩ := sieve (J n) (f n) l
  exact ⟨hn.trans_le (div_le_div_of_nonneg_right hl hS.le),
    lt_of_le_of_lt (div_le_div_of_nonneg_right hh hS.le) hu⟩

/-- Convergence of the Legendre image size normalized by the square-root scale. -/
lemma normalized (moments : H1) (analytic : H2) (sieve : H3) :
    Tendsto (fun n : ℕ => ((((Finset.Icc 1 n).filter Nat.Prime).image
      (fun p => ∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k)).card : ℝ) /
      Real.sqrt ((n : ℝ) / Real.log n)) atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
  let S (n : ℕ) := Real.sqrt ((n : ℝ) / Real.log n)
  let E (n : ℕ) := ((Finset.Icc 1 n).filter Nat.Prime).image
      (fun p => ∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / 4
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨B, hb, hh, l, hA⟩ := analytic η hη
  let J (n : ℕ) := (Finset.Icc 1 n).filter fun j : ℕ =>
    S n / B ≤ (j : ℝ) ∧ (j : ℝ) ≤ B * S n
  let f (n j : ℕ) := (((Finset.Icc 1 n).filter fun p =>
      p.Prime ∧ n < p ^ 2 ∧ n / p = j).card)
  let c (i : ℕ) := (2 : ℝ) ^ (i + 1) * (B ^ (2 * i + 1) - (1 / B) ^ (2 * i + 1)) /
      (((i + 1).factorial : ℝ) * (2 * (i : ℝ) + 1))
  have hm := moment_bounds sieve S J f c (moments B hb) l (Real.sqrt (2 * Real.pi)) η hη hA.1 hA.2
  filter_upwards [hm, prime_tail B hb] with n hc ht
  obtain ⟨hS, hX, heq, hsq, hpi⟩ := ht
  change 0 < S n at hS
  let X := S n * Real.log n / B
  let Q := (J n).filter fun j => 0 < f n j
  obtain ⟨hlo, hhi⟩ := hc hS
  have hcomp : Q.card ≤ (E n).card ∧
      (E n).card ≤ Q.card + ⌊S n / B⌋₊ + Nat.primeCounting ⌊X⌋₊ :=
    compare_bins n B (S n) X hX heq hsq
  have less : (Q.card : ℝ) / S n ≤ ((E n).card : ℝ) / S n :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hcomp.1) hS.le
  have hb0 : 0 < B := by linarith
  have more : ((E n).card : ℝ) / S n ≤ (Q.card : ℝ) / S n + η := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr hcomp.2
    rw [Nat.cast_add, Nat.cast_add] at hcast
    have hfloor := Nat.floor_le (div_nonneg hS.le hb0.le)
    have herr := mul_le_mul_of_nonneg_right hh hS.le
    change (Nat.primeCounting ⌊X⌋₊ : ℝ) ≤ (8 / B) * S n at hpi
    apply (div_le_iff₀ hS).mpr
    rw [add_mul, div_mul_cancel₀ _ hS.ne']
    have hh' : S n / B + (8 / B) * S n = (9 / B) * S n := by ring
    linarith
  change dist (((E n).card : ℝ) / S n) (Real.sqrt (2 * Real.pi)) < ε
  rw [Real.dist_eq, abs_lt]
  change Real.sqrt (2 * Real.pi) - 2 * η < (Q.card : ℝ) / S n at hlo
  change (Q.card : ℝ) / S n < Real.sqrt (2 * Real.pi) + 2 * η at hhi
  have hε' : ε = 4 * η := by dsimp only [η]; ring
  constructor <;> linarith

/-- Conversion from a limit on the natural scale to the precise squared
criterion in the parent. -/
lemma squared (F : ℕ → ℕ)
    (hf : Tendsto (fun n : ℕ => (F n : ℝ) /
      Real.sqrt ((n : ℝ) / Real.log n)) atTop (𝓝 (Real.sqrt (2 * Real.pi)))) :
    ∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      |(F n : ℝ) ^ 2 * Real.log n - 2 * Real.pi * n| * M ≤ 2 * Real.pi * n := by
  intro M _
  have err := (((hf.pow 2).sub_const (2 * Real.pi)).abs).mul_const (M : ℝ)
  rw [Real.sq_sqrt (by positivity), sub_self, abs_zero, zero_mul] at err
  have close := err.eventually_lt_const (by positivity : (0 : ℝ) < 2 * Real.pi)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 2, close] with n hn h
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl := Real.log_pos hn1
  have eq : (F n : ℝ) ^ 2 * Real.log n - 2 * Real.pi * n =
      (((F n : ℝ) / Real.sqrt ((n : ℝ) / Real.log n)) ^ 2 - 2 * Real.pi) * n := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [eq, abs_mul, abs_of_pos hn0, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt h) hn0.le

theorem main : H1 → H2 → H3 → OMA.R_Erdos912_erdos_912_variants_tao_R1.H2 := by
  intro h1 h2 h3
  exact squared (fun n => (((Finset.Icc 1 n).filter Nat.Prime).image
      (fun p => ∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k)).card)
    (normalized h1 h2 h3)

end OMA.R_Erdos912_erdos_912_variants_tao_R1_H2_R1

