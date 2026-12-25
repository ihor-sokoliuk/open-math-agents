import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R2

/-!
# A common number field for two monic factors

Lift the product to the integral closure and use transitivity of integrality.
Both coefficient sets together then generate a finite extension.
-/

-- Credit: @ihor-sokoliuk

open Polynomial

private lemma factor_integral {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {F P : S[X]} (hF : F.Monic) (hp : P.Monic) (hd : P ∣ F)
    (hi : ∀ n, IsIntegral R (F.coeff n)) (n : ℕ) : IsIntegral R (P.coeff n) := by
  obtain ⟨G, hg, _, hm⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic (p := F)
      (f := algebraMap (integralClosure R S) S)
      (F.lifts_iff_coeff_lifts.mpr (by simpa)) hF
  exact isIntegral_trans _ (Polynomial.isIntegral_coeff_of_dvd G P hm hp (by rw [hg]; exact hd) n)

private lemma lift_to_field (K : IntermediateField ℚ ℝ) (P : ℝ[X])
    (h : ∀ x ∈ P.coeffs, x ∈ K) :
    ∃ A : Polynomial K, A.map (algebraMap K ℝ) = P := by
  apply (mem_lifts _).mp
  apply (lifts_iff_coeffs_subset_range _).mpr
  intro x hx
  exact ⟨⟨x, h x hx⟩, rfl⟩

private lemma integral_in_field (K : IntermediateField ℚ ℝ) (P : ℝ[X])
    (h : ∀ n, IsIntegral ℤ (P.coeff n)) (A : Polynomial K) (hA : A.map (algebraMap K ℝ) = P)
    (n : ℕ) : IsIntegral ℤ (A.coeff n) := by
  apply (isIntegral_algebraMap_iff (algebraMap K ℝ).injective).mp
  rw [← coeff_map, hA]
  exact h n

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R2.H1 := by
  classical
  intro P Q hp hq hb
  have hP := factor_integral (hp.mul hq) hp (dvd_mul_right P Q) hb
  have hQ := factor_integral (hp.mul hq) hq (dvd_mul_left Q P) hb
  let s := P.coeffs ∪ Q.coeffs
  let K := IntermediateField.adjoin ℚ (s : Set ℝ)
  have mem (x : ℝ) (hx : x ∈ s) : x ∈ K := IntermediateField.subset_adjoin ℚ _ hx
  have hK : FiniteDimensional ℚ K := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    have hi : IsIntegral ℤ x := by
      rcases Finset.mem_union.mp hx with h | h
      · obtain ⟨n, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp h
        exact hP n
      · obtain ⟨n, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp h
        exact hQ n
    exact hi.tower_top
  obtain ⟨A, hA⟩ := lift_to_field K P fun x hx => mem x (Finset.mem_union_left _ hx)
  obtain ⟨B, hB⟩ := lift_to_field K Q fun x hx => mem x (Finset.mem_union_right _ hx)
  exact ⟨K, hK, A, B, hA, hB, integral_in_field K P hP A hA, integral_in_field K Q hQ B hB⟩
