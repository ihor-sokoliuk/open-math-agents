import OMAReductions.R_arxiv_2103_13542_R1_H3_R2

/-! Finite-family transfer from negligible absolute mixed moments. -/
namespace OMA.R_arxiv_2103_13542_R1_H3_R2

section


variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def diag (k : ℝ) (v : I → ℂ) := ∑ i, ‖v i‖ ^ (2*k)
noncomputable def mixed (k : ℝ) (v : I → ℂ) :=
  ∑ i, ∑ j, if i = j then (0:ℝ) else ‖v i‖ ^ k * ‖v j‖ ^ k
noncomputable def total (k : ℝ) (v : I → ℂ) := ‖∑ i, v i‖ ^ (2*k)
noncomputable def window (f : ℝ → ℝ) (T : ℝ) := ∫ t in T..(2*T), f t
noncomputable def scale (k T : ℝ) := T * Real.log T ^ (k^2)
noncomputable def values {q : ℕ} [NeZero q] (a : ℕ) (t : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  star (χ a) * χ.LFunction (1/2+t*Complex.I)


end

section
/-- Coprimality removes the residue-class weights from every absolute moment. -/
theorem norm_values {q : ℕ} [NeZero q] {a : ℕ} (ha : Nat.Coprime a q)
    (t : ℝ) (χ : DirichletCharacter ℂ q) :
    ‖values a t χ‖ = ‖χ.LFunction (1/2+t*Complex.I)‖ := by
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hn : ‖χ (a : ZMod q)‖ = 1 := by simpa using χ.unit_norm_eq_one hu.unit
  simp [values, hn]

theorem diag_values {q : ℕ} [NeZero q] {a : ℕ} (ha : Nat.Coprime a q) (t k : ℝ) :
    diag k (values (q:=q) a t) =
      ∑ χ : DirichletCharacter ℂ q, ‖χ.LFunction (1/2+t*Complex.I)‖^(2*k) := by
  simp only [diag,norm_values ha]

theorem mixed_values {q : ℕ} [NeZero q] {a : ℕ} (ha : Nat.Coprime a q) (t k : ℝ) :
    mixed k (values (q:=q) a t) =
      ∑ χ : DirichletCharacter ℂ q, ∑ ν : DirichletCharacter ℂ q,
        if χ = ν then (0:ℝ) else
          ‖χ.LFunction (1/2+t*Complex.I)‖^k * ‖ν.LFunction (1/2+t*Complex.I)‖^k := by
  simp only [mixed,norm_values ha]
end

section
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem continuous_diag {k : ℝ} (hk : 0 < k) : Continuous (diag (I:=I) k) := by
  unfold diag
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).norm.rpow_const (fun _ => Or.inr (by positivity))

omit [DecidableEq I] in
theorem continuous_total {k : ℝ} (hk : 0 < k) : Continuous (total (I:=I) k) := by
  unfold total
  exact (continuous_finsetSum _ fun i _ => continuous_apply i).norm.rpow_const (fun _ => Or.inr (by positivity))

theorem continuous_mixed {k : ℝ} (hk : 0 < k) : Continuous (mixed (I:=I) k) := by
  unfold mixed
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  split_ifs
  · exact continuous_const
  · exact ((continuous_apply i).norm.rpow_const (fun _ => Or.inr (by positivity))).mul
      ((continuous_apply j).norm.rpow_const (fun _ => Or.inr (by positivity)))

theorem mixed_nonnegative {k : ℝ} (v : I → ℂ) : 0 ≤ mixed k v := by
  unfold mixed
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => by split_ifs <;> positivity

theorem total_eq_diag_of_mixed_zero {k : ℝ} (hk : 0 < k) (v : I → ℂ)
    (h : mixed k v = 0) : total k v = diag k v := by
  classical
  by_cases hv : ∃ i, v i ≠ 0
  · obtain ⟨i,hi⟩ := hv
    have hrow := (sum_eq_zero_iff_of_nonneg (fun a (_ : a ∈ univ) =>
      sum_nonneg (s:=univ) (fun b (_ : b ∈ univ) => show 0 ≤
        (if a = b then (0:ℝ) else ‖v a‖^k * ‖v b‖^k) by split_ifs <;> positivity))).mp h i (mem_univ _)
    have haxis (j) (hj : j ≠ i) : v j = 0 := by
      by_contra hn
      have hz := (sum_eq_zero_iff_of_nonneg (fun b (_ : b ∈ univ) => show 0 ≤
        (if i = b then (0:ℝ) else ‖v i‖^k * ‖v b‖^k) by split_ifs <;> positivity)).mp hrow j (mem_univ _)
      have hpos := mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) k)
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) k)
      exact hpos.ne' (by simpa [Ne.symm hj] using hz)
    unfold diag total
    rw [sum_eq_single i (fun j _ hj => haxis j hj) (by simp),
      sum_eq_single i (fun j _ hj => by simp [haxis j hj, Real.zero_rpow (by positivity : 2*k ≠ 0)]) (by simp)]
  · push Not at hv
    simp [total, diag, hv, Real.zero_rpow (by positivity : 2*k ≠ 0)]

omit [DecidableEq I] in
theorem diag_pos {k : ℝ} {v : I → ℂ} (hv : v ≠ 0) : 0 < diag k v := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by contrapose! hv; ext i; exact hv i
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) _).trans_le
    (single_le_sum (fun j (_ : j ∈ univ) => Real.rpow_nonneg (norm_nonneg (v j)) (2*k)) (mem_univ i))

/-- Only single-coordinate vectors have zero overlap. Compactness excludes
a positive diagonal-relative error uniformly away from all such vectors. -/
theorem sphere_estimate {k ε : ℝ} (hk : 0 < k) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : I → ℂ, ‖v‖ = 1 →
      |total k v - diag k v| ≤ ε * diag k v + C * mixed k v := by
  let S := Metric.sphere (0 : I → ℂ) 1 ∩
    {v | ε * diag k v ≤ |total k v - diag k v|}
  have hs : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_le (continuous_const.mul (continuous_diag hk)) ((continuous_total hk).sub (continuous_diag hk)).abs)
  have hp (v) (hv : v ∈ S) : 0 < mixed k v := by
    apply lt_of_le_of_ne (mixed_nonnegative v)
    intro h
    have heq := total_eq_diag_of_mixed_zero hk v h.symm
    have hv0 : v ≠ 0 := by
      intro hz
      have := hv.1
      simp [hz] at this
    have hh := hv.2
    change ε * diag k v ≤ |total k v - diag k v| at hh
    rw [heq, sub_self, abs_zero] at hh
    exact (mul_pos he (diag_pos hv0)).not_ge hh
  by_cases hS : S.Nonempty
  · obtain ⟨w,hw,hmax⟩ := hs.exists_isMaxOn hS
      (((continuous_total hk).sub (continuous_diag hk)).abs.continuousOn.div
        (continuous_mixed hk).continuousOn (fun x hx => (hp x hx).ne'))
    let C := max 1 (|total k w - diag k w| / mixed k w)
    refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), fun v hv => ?_⟩
    have hn : 0 ≤ C * mixed k v := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (mixed_nonnegative v)
    by_cases h : ε * diag k v ≤ |total k v - diag k v|
    · have hmem : v ∈ S := ⟨by simpa using hv, h⟩
      have hh : |total k v - diag k v| / mixed k v ≤ C :=
        (hmax hmem).trans (le_max_right _ _)
      have hD : 0 ≤ diag k v := sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (v i)) _
      linarith [(div_le_iff₀ (hp v hmem)).mp hh, mul_nonneg he.le hD]
    · linarith
  · refine ⟨1,zero_lt_one,fun v hv => ?_⟩
    have h : ¬ ε * diag k v ≤ |total k v - diag k v| :=
      fun hh => hS ⟨v, by simpa using hv, hh⟩
    linarith [mixed_nonnegative (k:=k) v]
end

section
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem diag_smul (k s : ℝ) (hs : 0 ≤ s) (v : I → ℂ) :
    diag k (s • v) = s^(2*k) * diag k v := by
  simp [diag, Finset.mul_sum, Real.norm_eq_abs, abs_of_nonneg hs,
    Real.mul_rpow hs (norm_nonneg _)]

omit [DecidableEq I] in
theorem total_smul (k s : ℝ) (hs : 0 ≤ s) (v : I → ℂ) :
    total k (s • v) = s^(2*k) * total k v := by
  simp only [total, Pi.smul_apply, ← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs,
    Real.mul_rpow hs (norm_nonneg _)]

theorem mixed_smul (k s : ℝ) (hs : 0 ≤ s) (v : I → ℂ) :
    mixed k (s • v) = s^(2*k) * mixed k v := by
  by_cases hs0 : s = 0
  · subst s
    by_cases hk : k = 0
    · simp [mixed, hk]
    · simp [mixed, Real.zero_rpow hk, Real.zero_rpow (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hk)]
  have hfac : s^(2*k) = s^k*s^k := by rw [two_mul,Real.rpow_add (lt_of_le_of_ne hs (Ne.symm hs0))]
  simp only [mixed, Finset.mul_sum, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs,
    Real.mul_rpow hs (norm_nonneg _), hfac]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split_ifs <;> ring

theorem pointwise_estimate {k ε : ℝ} (hk : 0 < k) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : I → ℂ,
      |total k v - diag k v| ≤ ε * diag k v + C * mixed k v := by
  obtain ⟨C,hC,hs⟩ := sphere_estimate (I:=I) hk he
  refine ⟨C,hC,fun v => ?_⟩
  by_cases hv : v = 0
  · subst v
    simp [diag,total,mixed,Real.zero_rpow hk.ne',Real.zero_rpow (by positivity : 2*k ≠ 0)]
  have hn := norm_pos_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by simp [w,norm_smul,hn.ne']
  have hrestore : ‖v‖ • w = v := by simp [w,smul_smul,hn.ne']
  have hmul := mul_le_mul_of_nonneg_left (hs w hw) (Real.rpow_nonneg hn.le (2*k))
  rw [← hrestore, total_smul k _ hn.le, diag_smul k _ hn.le, mixed_smul k _ hn.le,
    ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hn.le _)]
  linarith only [hmul]
end

section
open Filter Asymptotics MeasureTheory

theorem window_estimate {I : Type*} [Fintype I] [DecidableEq I] (v : ℝ → I → ℂ)
    (hv : Continuous v) {k ε : ℝ} (hk : 0 < k) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T →
      |window (fun t => total k (v t)) T - window (fun t => diag k (v t)) T| ≤
        ε * window (fun t => diag k (v t)) T + C * window (fun t => mixed k (v t)) T := by
  obtain ⟨C,hC,hp⟩ := pointwise_estimate (I:=I) hk he
  refine ⟨C,hC,fun T hT => ?_⟩
  have hle : T ≤ 2*T := by linarith
  have hA : Continuous (fun t => total k (v t)) := (continuous_total hk).comp hv
  have hD : Continuous (fun t => diag k (v t)) := (continuous_diag hk).comp hv
  have hM : Continuous (fun t => mixed k (v t)) := (continuous_mixed hk).comp hv
  have hεD : Continuous (fun t => ε * diag k (v t)) := continuous_const.mul hD
  have hCM : Continuous (fun t => C * mixed k (v t)) := continuous_const.mul hM
  unfold window
  rw [← intervalIntegral.integral_sub (hA.intervalIntegrable _ _) (hD.intervalIntegrable _ _)]
  apply (intervalIntegral.abs_integral_le_integral_abs hle).trans
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hεD.intervalIntegrable _ _)
      (hCM.intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on hle ((hA.sub hD).abs.intervalIntegrable _ _)
    ((hεD.add hCM).intervalIntegrable _ _)
  exact fun t _ => hp (v t)

/-- Negligible integrated pairwise overlap transfers the leading diagonal
constant unchanged to the moment of the coherent sum. -/
theorem transfer : H3 := by
  intro I _ _ v hv k hk c hc hD hM
  let A := window fun t => total k (v t)
  let D := window fun t => diag k (v t)
  let M := window fun t => mixed k (v t)
  let G := fun T => c * scale k T
  change IsEquivalent atTop A G
  change (D-G) =o[atTop] G at hD
  change M =o[atTop] scale k at hM
  have hAD : (A-D) =o[atTop] G := by
    apply isLittleO_iff.mpr
    intro ε he
    obtain ⟨C,hC,hbound⟩ := window_estimate v hv hk (show 0 < ε/4 by positivity)
    filter_upwards [eventually_ge_atTop (0:ℝ), hD.bound (show (0:ℝ)<1 by norm_num),
      hM.bound (show 0 < ε*c/(2*C) by positivity)] with T hT hd hm
    change |A T - D T| ≤ ε * |G T|
    change |D T-G T| ≤ 1*|G T| at hd
    change |M T| ≤ ε*c/(2*C)*|scale k T| at hm
    have hg : |G T| = c * |scale k T| := by simp [G,abs_mul,abs_of_pos hc]
    have hd' : D T ≤ 2 * |G T| := by linarith [le_abs_self (D T-G T), le_abs_self (G T)]
    have hm' : C * M T ≤ ε / 2 * |G T| := calc
      C * M T ≤ C * (ε*c/(2*C)*|scale k T|) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hm) hC.le
      _ = ε/2 * |G T| := by rw [hg]; field_simp
    calc
      |A T - D T| ≤ ε/4 * D T + C*M T := hbound T hT
      _ ≤ ε/4 * (2 * |G T|) + ε/2 * |G T| :=
        add_le_add (mul_le_mul_of_nonneg_left hd' (by positivity)) hm'
      _ = ε * |G T| := by ring
  change (A-G) =o[atTop] G
  have hsum : A - G = (A - D) + (D - G) := by abel
  rw [hsum]
  exact hAD.add hD
end

end OMA.R_arxiv_2103_13542_R1_H3_R2

theorem OMA.solution : OMA.R_arxiv_2103_13542_R1_H3_R2.H3 := OMA.R_arxiv_2103_13542_R1_H3_R2.transfer
