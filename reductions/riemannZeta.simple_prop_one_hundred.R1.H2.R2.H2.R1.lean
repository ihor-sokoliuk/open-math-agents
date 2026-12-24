import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H2_R2

-- Credit: @ihor-sokoliuk

/-!
The parent reduction
reductions/riemannZeta.simple_prop_one_hundred.R1.H2.R2.lean
identifies the triangular sum with the short-interval second moment
in Goldston, Lee, Schettler and Suriajaya, arXiv:2503.15449v4, (6.1).
Here the interval-overlap identity is exact for arbitrary finite weighted
families. Centering over the entire support contributes a boundary term.
All ordered pairs remain in the sum, including ties in height.
-/

namespace OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R2_H2_R1

open ZetaZeros Filter MeasureTheory Set Classical
open scoped Topology

/-- Exact centered second moment on the full support of the windows.
The real weights are arbitrary and the location map need not be injective. -/
def H1 : Prop :=
  ∀ (I : Type) (Z : Finset I) (t m : I → ℝ) (B A : ℝ), 0 < B → 0 ≤ A →
    (∀ i ∈ Z, t i ∈ Icc 0 A) →
    let C := fun x : ℝ => ∑ i ∈ Z, (Icc (t i) (t i+B)).indicator (fun _ => m i) x
    (∫ x in Icc 0 (A+B), (C x - B)^2) =
      B * (∑ i ∈ Z, ∑ j ∈ Z, m i * m j * max 0 (1 - |t j - t i| / B)) -
      2 * B^2 * (∑ i ∈ Z, m i) + B^2 * (A+B)

/-- Only the upper side of the leading zero-count asymptotic is needed. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℝ in atTop,
    (1-δ) * N riemannZeta 0 T ≤ T * (Real.log T / (2 * Real.pi))

/-- The mean square centered at B is little-o of B times the zero count,
with B fixed before T tends to infinity. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ B : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
    ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta 0 T →
    let L := Real.log T / (2 * Real.pi)
    let m := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
    let C := fun x : ℝ => ∑ z ∈ Z,
      (Icc (z.im * L) (z.im * L + B)).indicator (fun _ => m z) x
    (∫ x in Icc 0 (T*L+B), (C x - B)^2) ≤ ε * B * N riemannZeta 0 T

/-- Transfer from the leading asymptotic used in the parent. -/
theorem normalization (h : OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R2.H3) : H2 := by
  intro δ hδ
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    h.eventually (gt_mem_nhds (show 1 < 1 + δ by linarith))] with T hT hratio
  have ha : 0 < T * (Real.log T / (2 * Real.pi)) :=
    mul_pos (by linarith) (div_pos (Real.log_pos hT) (by positivity))
  have top := (div_lt_iff₀ ha).mp hratio
  have nn : (0 : ℝ) ≤ N riemannZeta 0 T := Nat.cast_nonneg _
  rcases le_total (N riemannZeta 0 T : ℝ) (T * (Real.log T / (2 * Real.pi))) with hle|hle
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hle hδ.le]

/-- The main inequality keeps the support correction B³. -/
theorem from_variance {B A M V Q ε : ℝ} (hB : 0 < B)
    (identity : V = B * Q - 2 * B^2 * M + B^2 * (A+B))
    (norm : (1 - ε / 2 / B) * M ≤ A)
    (variance : V ≤ ε / 2 * B * M) : Q ≤ (B+ε)*M := by
  have hnorm := mul_le_mul_of_nonneg_left norm (sq_nonneg B)
  have heq : B^2 * ((1 - ε / 2 / B) * M) = B^2*M - (ε/2)*B*M := by
    field_simp
  rw [heq] at hnorm
  apply le_of_mul_le_mul_left _ hB
  linarith [show 0 ≤ B^3 by positivity]

/-- Application to the actual multiplicity function, with the original
normalization of the ordinate differences. -/
theorem exact_zeta (moment : H1) {T B : ℝ} (hT : 1 < T) (hB : 0 < B)
    {Z : Finset ℂ} (hZ : (Z : Set ℂ) = nontrivialZeros riemannZeta 0 T) :
    let L := Real.log T / (2 * Real.pi)
    let m := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
    let C := fun x : ℝ => ∑ z ∈ Z,
      (Icc (z.im * L) (z.im * L + B)).indicator (fun _ => m z) x
    let K := fun u : ℝ => max 0 (1 - |u| * L / B)
    (∫ x in Icc 0 (T*L+B), (C x - B)^2) =
      B * (∑ z ∈ Z, ∑ w ∈ Z, m z * m w * K (w.im - z.im)) -
      2 * B^2 * N riemannZeta 0 T + B^2 * (T*L+B) := by
  intro L m C K
  have hL : 0 < L := div_pos (Real.log_pos hT) (by positivity)
  have inside (z : ℂ) (hz : z ∈ Z) : z.im * L ∈ Icc 0 (T*L) := by
    have h : z ∈ nontrivialZeros riemannZeta 0 T := by rw [← hZ]; exact hz
    exact ⟨(mul_pos h.2.2.2.1 hL).le,mul_le_mul_of_nonneg_right h.2.2.2.2 hL.le⟩
  have iden := moment ℂ Z (fun z => z.im * L) m B (T*L) hB
    (mul_nonneg (by linarith) hL.le) inside
  have eq (z w : ℂ) : |w.im * L - z.im * L| = |w.im - z.im| * L := by
    rw [← sub_mul,abs_mul,abs_of_pos hL]
  rw [OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R2.count_eq hZ]
  simpa only [eq] using iden

theorem main : H1 → H2 → H3 → OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R2.H2 := by
  intro moment norm var ε hε
  have half : 0 < ε / 2 := by positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ), var (ε/2) half] with B hB hv
  filter_upwards [eventually_gt_atTop (1 : ℝ), norm (ε/2/B) (div_pos half hB), hv]
    with T hT hn hw
  intro Z hZ
  exact from_variance hB (exact_zeta moment hT hB hZ) hn (hw Z hZ)

end OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R2_H2_R1
