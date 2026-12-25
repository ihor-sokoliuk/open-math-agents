import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1

/-!
# A complex cancellation obstruction for normalized binary products

The first fractional pair sums to one. Kronecker's theorem applied to the
product of its two entries forces a large conjugate under a common embedding.
The first-split calculation is adapted from
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Mathoverflow339137.mathoverflow_339137.R1.H2.R1.lean
-/

-- Credit: @ihor-sokoliuk

open Polynomial Finset Mathoverflow339137
open OMA.R_Mathoverflow339137_mathoverflow_339137_R1

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R2

/-- Both factors can be lifted to one number field, with algebraic-integer coefficients. -/
def H1 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, IsIntegral ℤ ((P * Q).coeff n)) →
    ∃ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K ∧
      ∃ A B : Polynomial K, A.map (algebraMap K ℝ) = P ∧ B.map (algebraMap K ℝ) = Q ∧
        (∀ n, IsIntegral ℤ (A.coeff n)) ∧ (∀ n, IsIntegral ℤ (B.coeff n))

/-- Open cancellation bound for conjugate factorizations. Only the first
possible nonbinary position has to be tested. -/
def H2 : Prop := ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 7 ≤ P.natDegree → P.natDegree < Q.natDegree →
    IsZeroOne (P * Q) → (∃ k < (P * Q).natDegree, (P * Q).coeff k = 0) →
    P.reverse ≠ P → Q.reverse ≠ Q →
    ∀ t, 0 < t → t < P.natDegree →
      (∀ j < t, (P.coeff j = 0 ∨ P.coeff j = 1) ∧ (Q.coeff j = 0 ∨ Q.coeff j = 1)) →
      ∀ (K : IntermediateField ℚ ℝ), FiniteDimensional ℚ K →
      ∀ (A B : Polynomial K) (σ : K →+* ℂ),
        A.map (algebraMap K ℝ) = P → B.map (algebraMap K ℝ) = Q →
        A.map σ * B.map σ = (P * Q).map Complex.ofRealHom →
        (A.map σ).coeff t + (B.map σ).coeff t = 1 →
        -(1 / 2 : ℝ) ≤ ((A.map σ).coeff t * star ((B.map σ).coeff t)).re

lemma first_split {P Q : ℝ[X]} (hP : P.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hcon : ¬ ∀ n, P.coeff n = 0 ∨ P.coeff n = 1) :
    ∃ t, 0 < t ∧ t < P.natDegree ∧
      (∀ j < t, (P.coeff j = 0 ∨ P.coeff j = 1) ∧ (Q.coeff j = 0 ∨ Q.coeff j = 1)) ∧
      0 < P.coeff t ∧ 0 < Q.coeff t ∧ P.coeff t + Q.coeff t = 1 := by
  have hex : ∃ t, ¬ ((P.coeff t = 0 ∨ P.coeff t = 1) ∧ (Q.coeff t = 0 ∨ Q.coeff t = 1)) := by
    by_contra hall
    push Not at hall
    exact hcon fun n => (hall n).1
  classical
  let t := Nat.find hex
  have ht : ¬ ((P.coeff t = 0 ∨ P.coeff t = 1) ∧ (Q.coeff t = 0 ∨ Q.coeff t = 1)) :=
    Nat.find_spec hex
  have hbelow : ∀ i < t, (P.coeff i = 0 ∨ P.coeff i = 1) ∧ (Q.coeff i = 0 ∨ Q.coeff i = 1) := by
    intro i hi
    exact not_not.mp (Nat.find_min hex hi)
  have ht0 : t ≠ 0 := by
    intro h0
    apply ht
    rw [h0, hp0, hq0]
    exact ⟨Or.inr rfl, Or.inr rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ,
      ∑ x ∈ ((antidiagonal t).erase (0, t)).erase (t, 0), P.coeff x.1 * Q.coeff x.2 = s := by
    apply OMA.R_Mathoverflow339137_mathoverflow_339137_R1.sum_nat
    intro x hx
    have hx1 := Finset.mem_erase.mp hx
    have hx2 := Finset.mem_erase.mp hx1.2
    have hx3 := mem_antidiagonal.mp hx2.2
    have hne1 : x.1 ≠ 0 := by
      intro h0
      apply hx2.1
      exact Prod.ext h0 (by show x.2 = t; omega)
    have hne2 : x.2 ≠ 0 := by
      intro h0
      apply hx1.1
      exact Prod.ext (by show x.1 = t; omega) h0
    have hlt1 : x.1 < t := by omega
    have hlt2 : x.2 < t := by omega
    rcases (hbelow x.1 hlt1).1 with h1 | h1 <;> rcases (hbelow x.2 hlt2).2 with h2 | h2
    exacts [⟨0, by simp [h1, h2]⟩, ⟨0, by simp [h1, h2]⟩, ⟨0, by simp [h1, h2]⟩,
      ⟨1, by simp [h1, h2]⟩]
  have hrt := hR t
  rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.coeff_split P Q ht0, hs, hp0, hq0] at hrt
  have hpt := hp t
  have hqt := hq t
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hsum_pos : 0 < P.coeff t + Q.coeff t := by
    by_contra hle
    push Not at hle
    have hpz : P.coeff t = 0 := by linarith
    have hqz : Q.coeff t = 0 := by linarith
    exact ht ⟨Or.inl hpz, Or.inl hqz⟩
  have hsum1 : P.coeff t + Q.coeff t = 1 := by
    rcases hrt with h | h
    · linarith
    · rcases Nat.eq_zero_or_pos s with h0 | hpos
      · rw [h0, Nat.cast_zero] at h
        linarith
      · have : (1 : ℝ) ≤ s := by exact_mod_cast hpos
        linarith
  have hpt_pos : 0 < P.coeff t := by
    by_contra hle
    push Not at hle
    have hpz : P.coeff t = 0 := le_antisymm hle hpt
    have hq1' : Q.coeff t = 1 := by linarith
    exact ht ⟨Or.inl hpz, Or.inr hq1'⟩
  have hqt_pos : 0 < Q.coeff t := by
    by_contra hle
    push Not at hle
    have hqz : Q.coeff t = 0 := le_antisymm hle hqt
    have hp1' : P.coeff t = 1 := by linarith
    exact ht ⟨Or.inr hp1', Or.inl hqz⟩
  refine ⟨t, Nat.pos_of_ne_zero ht0, ?_, hbelow, hpt_pos, hqt_pos, hsum1⟩
  by_contra! h
  rcases eq_or_lt_of_le h with he | hlt
  · have hmon : P.coeff t = 1 := by rw [← he, hP.coeff_natDegree]
    linarith only [hqt_pos, hsum1, hmon]
  · exact hpt_pos.ne' (coeff_eq_zero_of_natDegree_lt hlt)

/-- A positive algebraic integer below one has a conjugate strictly outside
the closed unit disk, even when the embedding must act on the whole field. -/
lemma large_image (K : IntermediateField ℚ ℝ) (hK : FiniteDimensional ℚ K)
    (x : K) (hi : IsIntegral ℤ x) (hpos : 0 < algebraMap K ℝ x)
    (hlt : algebraMap K ℝ x < 1) : ∃ σ : K →+* ℂ, 1 < ‖σ x‖ := by
  let _ : NumberField K := { to_finiteDimensional := hK }
  have hx : x ≠ 0 := fun h => hpos.ne' (by rw [h, map_zero])
  by_contra! h
  obtain ⟨n, hn, he⟩ :=
    NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hx hi h
  have eq := congrArg (algebraMap K ℝ) he
  rw [map_pow, map_one] at eq
  exact (pow_lt_one₀ hpos.le hlt hn.ne').ne eq

/-- The large product forces genuinely negative correlation. -/
lemma negative_pair {x y : ℂ} (h : x + y = 1) (hm : 1 < ‖x * y‖) :
    (x * star y).re < -(1 / 2 : ℝ) := by
  have he := Complex.normSq_add x y
  rw [h, Complex.normSq_one, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at he
  rw [norm_mul] at hm
  rw [Complex.star_def]
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- Every complex embedding sends the lifted product to the same binary polynomial. -/
lemma transport {P Q : ℝ[X]} (hR : IsZeroOne (P * Q))
    {K : IntermediateField ℚ ℝ} {A B : Polynomial K}
    (hA : A.map (algebraMap K ℝ) = P) (hB : B.map (algebraMap K ℝ) = Q)
    (σ : K →+* ℂ) : A.map σ * B.map σ = (P * Q).map Complex.ofRealHom := by
  have h : (A * B).map (algebraMap K ℝ) = P * Q := by rw [Polynomial.map_mul, hA, hB]
  rw [← Polynomial.map_mul]
  ext n
  rw [coeff_map, coeff_map]
  have hc : algebraMap K ℝ ((A * B).coeff n) = (P * Q).coeff n := by
    rw [← coeff_map, h]
  rcases (isZeroOne_iff _).mp hR n with hn | hn
  · have hz := (algebraMap K ℝ).injective ((hc.trans hn).trans (map_zero _).symm)
    rw [hz, hn, map_zero, map_zero]
  · have hu := (algebraMap K ℝ).injective ((hc.trans hn).trans (map_one _).symm)
    rw [hu, hn, map_one, map_one]

/-- For binary P the proposed estimate holds with real part zero. -/
lemma bound_of_parent (parent : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.H2) : H2 := by
  intro P Q hP hQ hp hq hp0 hq0 hdeg hlt hR hgap hrev hrev' t _ _ _ K _ A B σ hA _ _ hs
  have ht := (isZeroOne_iff _).mp
    (parent P Q hP hQ hp hq hp0 hq0 hdeg hlt hR hgap hrev hrev') t
  rw [← hA, coeff_map] at ht
  rw [coeff_map, coeff_map] at hs ⊢
  have ez : σ (A.coeff t) * star (σ (B.coeff t)) = 0 := by
    rcases ht with ht | ht
    · have hz : A.coeff t = 0 := (algebraMap K ℝ).injective (ht.trans (map_zero _).symm)
      rw [hz, map_zero, zero_mul]
    · have hu : A.coeff t = 1 := (algebraMap K ℝ).injective (ht.trans (map_one _).symm)
      rw [hu, map_one] at hs
      have hz : σ (B.coeff t) = 0 := add_left_cancel (hs.trans (add_zero _).symm)
      rw [hz, star_zero, mul_zero]
  rw [ez, Complex.zero_re]
  norm_num

theorem main : H1 → H2 → OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.H2 := by
  intro liftPair bound P Q hP hQ hp hq hp0 hq0 hdeg hlt hR hgap hrev hrev'
  rw [isZeroOne_iff]
  by_contra hbad
  obtain ⟨t, ht, htm, hbelow, hx, hy, hsum⟩ :=
    first_split hP hp hq hp0 hq0 ((isZeroOne_iff _).mp hR) hbad
  have hi (n : ℕ) : IsIntegral ℤ ((P * Q).coeff n) := by
    rcases (isZeroOne_iff _).mp hR n with he | he
    · rw [he]
      exact isIntegral_zero
    · rw [he]
      exact isIntegral_one
  obtain ⟨K, hK, A, B, hA, hB, hAi, hBi⟩ := liftPair P Q hP hQ hi
  have hAt : algebraMap K ℝ (A.coeff t) = P.coeff t := by rw [← coeff_map, hA]
  have hBt : algebraMap K ℝ (B.coeff t) = Q.coeff t := by rw [← coeff_map, hB]
  have he : A.coeff t + B.coeff t = 1 := by
    apply (algebraMap K ℝ).injective
    rw [map_add, hAt, hBt, hsum, map_one]
  have hxy : algebraMap K ℝ (A.coeff t * B.coeff t) = P.coeff t * Q.coeff t := by
    rw [map_mul, hAt, hBt]
  obtain ⟨σ, hσ⟩ := large_image K hK _ ((hAi t).mul (hBi t))
    (by rw [hxy]; exact mul_pos hx hy)
    (by rw [hxy]; nlinarith [sq_nonneg (P.coeff t - Q.coeff t),
      congrArg (fun z : ℝ => z ^ 2) hsum])
  have hs : (A.map σ).coeff t + (B.map σ).coeff t = 1 := by
    rw [coeff_map, coeff_map, ← map_add, he, map_one]
  have hm : 1 < ‖(A.map σ).coeff t * (B.map σ).coeff t‖ := by
    rw [coeff_map, coeff_map, ← map_mul]
    exact hσ
  exact (negative_pair hs hm).not_ge
    (bound P Q hP hQ hp hq hp0 hq0 hdeg hlt hR hgap hrev hrev' t ht htm hbelow
      K hK A B σ hA hB (transport hR hA hB σ) hs)

end OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R2
