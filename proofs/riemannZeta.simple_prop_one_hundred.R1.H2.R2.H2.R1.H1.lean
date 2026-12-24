import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H2_R2_H2_R1

-- Credit: @ihor-sokoliuk

/-!
Integrate weighted closed intervals and their pairwise intersections.
The overlap calculation includes coincident locations and endpoints.
-/

open MeasureTheory Set

private theorem interval_overlap (a b B : ℝ) (hB : 0 < B) :
    volume.real (Icc a (a+B) ∩ Icc b (b+B)) =
      B * max 0 (1 - |b-a| / B) := by
  have h : min (a+B) (b+B) - max a b = B - |b-a| := by
    rcases le_total a b with h|h
    · rw [max_eq_right h,min_eq_left (by linarith),abs_of_nonneg (by linarith)]
      ring
    · rw [max_eq_left h,min_eq_right (by linarith),abs_of_nonpos (by linarith)]
      ring
  rw [Icc_inter_Icc,Real.volume_real_Icc,h,
    mul_max_of_nonneg _ _ hB.le, mul_zero, mul_sub, mul_one, mul_div_cancel₀ _ hB.ne']
  exact max_comm _ _

theorem OMA.solution : OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R2_H2_R1.H1 := by
  classical
  intro I Z t m B A hB hA inside C
  let D := Icc 0 (A+B)
  let μ := volume.restrict D
  have : IsFiniteMeasure μ := by unfold μ D; infer_instance
  let J (i : I) := Icc (t i) (t i + B)
  let F (i : I) := (J i).indicator (fun _ => m i)
  have sub (i : I) (hi : i ∈ Z) : J i ⊆ D := by
    obtain ⟨hl,hu⟩ := inside i hi
    exact Icc_subset_Icc hl (add_le_add_left hu B)
  have hF (i : I) : Integrable (F i) μ :=
    (integrable_const (m i)).indicator measurableSet_Icc
  have point (i j : I) (x : ℝ) :
      F i x * F j x = (J i ∩ J j).indicator (fun _ => m i * m j) x := by
    by_cases hi : x ∈ J i <;> by_cases hj : x ∈ J j <;> simp [F,hi,hj]
  have hFF (i j : I) : Integrable (fun x => F i x * F j x) μ := by
    simp_rw [point]
    exact (integrable_const _).indicator (measurableSet_Icc.inter measurableSet_Icc)
  have first (i : I) (hi : i ∈ Z) : (∫ x, F i x ∂μ) = B * m i := by
    unfold F μ
    rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr (sub i hi),
      setIntegral_const, smul_eq_mul,Real.volume_real_Icc_of_le (by linarith : t i ≤ t i+B)]
    ring
  have second (i j : I) (hi : i ∈ Z) :
      (∫ x, F i x * F j x ∂μ) =
        B * (m i * m j * max 0 (1 - |t j - t i| / B)) := by
    simp_rw [point]
    unfold μ
    rw [setIntegral_indicator (measurableSet_Icc.inter measurableSet_Icc),
      inter_eq_right.mpr (inter_subset_left.trans (sub i hi)), setIntegral_const,
      smul_eq_mul, interval_overlap (t i) (t j) B hB]
    ring
  have hC : Integrable C μ := integrable_finsetSum Z (f := F) (fun i _ => hF i)
  have mass : (∫ x, C x ∂μ) = B * (∑ i ∈ Z, m i) := by
    change (∫ x, ∑ i ∈ Z, F i x ∂μ) = _
    rw [integral_finsetSum Z (f := F) (fun i _ => hF i), Finset.mul_sum]
    exact Finset.sum_congr rfl first
  have square (x : ℝ) : C x ^ 2 = ∑ i ∈ Z, ∑ j ∈ Z, F i x * F j x := by
    change (∑ i ∈ Z, F i x)^2 = _
    simp only [sq,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  have hrow (i : I) : Integrable (fun x => ∑ j ∈ Z, F i x * F j x) μ :=
    integrable_finsetSum Z (f := fun j x => F i x * F j x) (fun j _ => hFF i j)
  have hsq : Integrable (fun x => C x ^ 2) μ := by
    simp_rw [square]
    exact integrable_finsetSum Z (f := fun i x => ∑ j ∈ Z, F i x * F j x) (fun i _ => hrow i)
  have energy : (∫ x, C x ^ 2 ∂μ) =
      B * (∑ i ∈ Z, ∑ j ∈ Z, m i * m j * max 0 (1 - |t j - t i| / B)) := by
    simp_rw [square]
    rw [integral_finsetSum Z (f := fun i x => ∑ j ∈ Z, F i x * F j x) (fun i _ => hrow i),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum Z (f := fun j x => F i x * F j x) (fun j _ => hFF i j),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => second i j hi
  have const : (∫ _x : ℝ, B^2 ∂μ) = (A+B)*B^2 := by
    unfold μ D
    rw [setIntegral_const, smul_eq_mul,Real.volume_real_Icc_of_le (by linarith),sub_zero]
  change (∫ x, (C x - B)^2 ∂μ) = _
  have ex (x : ℝ) : (C x - B)^2 = C x ^ 2 - (2*B) * C x + B^2 := by ring
  simp_rw [ex]
  rw [integral_add (hsq.sub' (hC.const_mul (2*B))) (integrable_const (B^2)),
    integral_sub hsq (hC.const_mul (2*B)), integral_const_mul, mass, energy, const]
  ring
