import OMAReductions.R_oeis_a072105_R1

-- Reduction by @ihor-sokoliuk. The even and odd raw sums have separate quadratic growth targets.
namespace OMA.R_oeis_a072105_R1_H2_R1
open OMA.S_oeis_a072105
open Filter Finset
open scoped Topology

theorem sparse_sum (u : ℕ → ℝ) (p : ℕ) (hp : p < 2) (N : ℕ) :
    ∑ i ∈ range N, (if i%2 = p then u (i/2) else 0) =
      ∑ k ∈ range ((N+1-p)/2), u k := by
  induction N with
  | zero => simp [show (0+1-p)/2=0 by omega]
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : n%2=p
    · rw [if_pos h, show (n+1+1-p)/2=(n+1-p)/2+1 by omega, sum_range_succ,
        show n/2=(n+1-p)/2 by omega]
    · rw [if_neg h, add_zero, show (n+1+1-p)/2=(n+1-p)/2 by omega]

theorem sparse_mean (u : ℕ → ℝ) (p : ℕ) (hp : p < 2) (L : ℝ)
    (hu : Tendsto (fun n : ℕ => (n⁻¹ : ℝ) * ∑ i ∈ range n, u i) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (n⁻¹ : ℝ) * ∑ i ∈ range n,
      (if i%2=p then u (i/2) else 0)) atTop (𝓝 (L/2)) := by
  let K (n : ℕ) := (n+1-p)/2
  have hk : Tendsto K atTop atTop := tendsto_atTop.2 fun b => by
    filter_upwards [eventually_ge_atTop (2*b+2)] with n hn
    dsimp [K]
    omega
  have hr : Tendsto (fun n : ℕ => (K n : ℝ)/(n:ℝ)) atTop (𝓝 (1/2 : ℝ)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hx : 0 < (n:ℝ) := by exact_mod_cast hn
    have hl : n ≤ 2*K n+1 := by dsimp [K]; omega
    have hh : 2*K n ≤ n+1 := by dsimp [K]; omega
    have hl' : (n:ℝ) ≤ 2*(K n:ℝ)+1 := by exact_mod_cast hl
    have hh' : 2*(K n:ℝ) ≤ n+1 := by exact_mod_cast hh
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> field_simp <;> linarith
  have h := hr.mul (hu.comp hk)
  rw [show (1/2:ℝ)*L=L/2 by ring] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hkn : K n ≠ 0 := by dsimp [K]; omega
  have hkR : (K n:ℝ) ≠ 0 := by exact_mod_cast hkn
  simp only [Function.comp_apply, sparse_sum u p hp]
  change (K n:ℝ)/n * ((K n:ℝ)⁻¹ * _) = (n:ℝ)⁻¹ * _
  field_simp
  rfl

theorem icc_from_range (f g : ℕ → ℝ) (hfg : f =ᶠ[atTop] g) (L : ℝ)
    (hg : Tendsto (fun n : ℕ => (n⁻¹ : ℝ) * ∑ i ∈ range n, g i) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (1/(n:ℝ)) * ∑ i ∈ Icc 1 n, f i) atTop (𝓝 L) := by
  have hd : Tendsto (fun i => f i - g i) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hfg] with i hi
    simp [hi]
  have hf := hd.cesaro.add hg
  simp only [sum_sub_distrib, mul_sub, sub_add_cancel, zero_add] at hf
  have hs := (tendsto_add_atTop_iff_nat 1).mpr hf
  have hr := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  rw [add_zero] at hr
  have hz := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (f 0)
  have h := (hr.mul hs).sub hz
  rw [one_mul, zero_mul, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : Icc 1 n = (range (n+1)).erase 0 := by ext i; simp; omega
  have hsum := sum_erase_add (range (n+1)) f (by simp : 0 ∈ range (n+1))
  rw [← he] at hsum
  change (1+1/(n:ℝ))*(((n+1:ℕ):ℝ)⁻¹*_) - 1/(n:ℝ)*f 0 = _
  rw [← hsum, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem quadratic_to_weighted (a : ℕ → ℝ) (p D : ℝ) (hp : 0 ≤ p)
    (hq : Tendsto (fun n : ℕ => (∑ i ∈ range n, a i)/(n:ℝ)^2) atTop (𝓝 D)) :
    Tendsto (fun n : ℕ => (n⁻¹:ℝ) * ∑ i ∈ range n, a i/(2*i+p)) atTop (𝓝 D) := by
  let S (n : ℕ) := ∑ i ∈ range n, a i
  let F (n : ℕ) := S n/(2*n+p)
  let r (n : ℕ) := (n:ℝ)/(2*n+p)
  have hr : Tendsto r atTop (𝓝 (1/2)) := by
    have h := (tendsto_natCast_div_add_atTop (p/2)).div_const 2
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp' : 0 < (n:ℝ) := by exact_mod_cast hn
    dsimp [r]
    have h₁ : 0 < (n:ℝ)+p/2 := by linarith
    have h₂ : 0 < 2*(n:ℝ)+p := by linarith
    field_simp
  have hfac := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  rw [add_zero] at hfac
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)/(2*n+p)) atTop (𝓝 (1/2)) := by
    have h := hr.mul hfac
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp' : 0 < (n:ℝ) := by exact_mod_cast hn
    dsimp [r]; field_simp
  let v (n : ℕ) := a n/(2*n+p) - (F (n+1)-F n)
  have hv : Tendsto v atTop (𝓝 (D/2)) := by
    have h := ((((tendsto_add_atTop_iff_nat 1).mpr hq).mul
      ((tendsto_add_atTop_iff_nat 1).mpr hr)).mul ht).const_mul 2
    rw [show 2*(D*(1/2)*(1/2))=D/2 by ring] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp' : 0 < (n:ℝ) := by exact_mod_cast hn
    have h₁ : 0 < 2*(n:ℝ)+p := by linarith
    have h₂ : 0 < 2*((n:ℝ)+1)+p := by linarith
    simp only [v,F,S,r,sum_range_succ, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hf : Tendsto (fun n : ℕ => (n⁻¹:ℝ)*(F n-F 0)) atTop (𝓝 (D/2)) := by
    have h := hq.mul hr
    rw [show D*(1/2)=D/2 by ring] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp' : 0 < (n:ℝ) := by exact_mod_cast hn
    simp [F,S,r]
    field_simp
  have h := hv.cesaro.add hf
  rw [show D/2+D/2=D by ring] at h
  apply h.congr
  intro n
  simp only [v]
  rw [sum_sub_distrib, sum_range_sub F]
  ring

def H1 : Prop := ∀ x : ℕ, (x=3 ∨ x=5 ∨ 6<x) →
  Tendsto (fun n : ℕ => (∑ k ∈ range n, if cSeq x (2*k)%2=0 then
    (cSeq x (2*k):ℝ) else 0)/(n:ℝ)^2) atTop (𝓝 ((22359:ℝ)/5032/2))

def H2 : Prop := ∀ x : ℕ, (x=3 ∨ x=5 ∨ 6<x) →
  Tendsto (fun n : ℕ => (∑ k ∈ range n, if cSeq x (2*k)%2≠0 then
    (cSeq x (2*k):ℝ) else 0)/(n:ℝ)^2) atTop (𝓝 ((3433:ℝ)/888/2))

theorem main : H1 → H2 → OMA.R_oeis_a072105_R1.H2 := by
  intro h₁ h₂ x hx
  dsimp only
  intro b e
  let a (k : ℕ) : ℝ := if decide (cSeq x (2*k)%2=0)=e then (cSeq x (2*k):ℝ) else 0
  let C : ℝ := if e then 22359/5032 else 3433/888
  let p : ℕ := if b then 0 else 1
  have hp : p < 2 := by cases b <;> decide
  have hq : Tendsto (fun n : ℕ => (∑ i ∈ range n, a i)/(n:ℝ)^2) atTop (𝓝 (C/2)) := by
    cases e
    · simpa [a,C,div_div] using h₂ x hx
    · simpa [a,C,div_div] using h₁ x hx
  have hw := quadratic_to_weighted a (p:ℝ) (C/2) (by positivity) hq
  have hs := sparse_mean _ p hp _ hw
  rw [show C/2/2=C/4 by ring] at hs
  apply icc_from_range _ _ _ _ hs
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hne : n ≠ 1 := by omega
  simp only [if_neg hne]
  by_cases hnp : n%2=p
  · have heq : (n:ℝ) = 2*((n/2:ℕ):ℝ) + (p:ℝ) := by
      exact_mod_cast (show n=2*(n/2)+p by omega)
    have hb : decide (n%2=0)=b := by cases b <;> simp_all [p]
    rw [if_pos hnp]
    simp only [hb, true_and]
    dsimp [a]
    rw [heq]
    split_ifs <;> simp_all only [zero_div]
  · have hb : decide (n%2=0)≠b := by cases b <;> simp_all [p]
    simp [hnp,hb]

end OMA.R_oeis_a072105_R1_H2_R1
