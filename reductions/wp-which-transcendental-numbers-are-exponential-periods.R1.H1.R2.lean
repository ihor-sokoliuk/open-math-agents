import OMAReductions.R_wp_which_transcendental_numbers_are_exponential_periods_R1

-- Credit: @ihor-sokoliuk
/-!
Write a real period as the difference of two finite semialgebraic volumes.
The strict polynomial cut defining each subgraph also handles denominator zeros.
Compact realization of positive differences and a separate integrality conjecture
for compact volumes would then obstruct inverting the circle period.
-/

namespace OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1_H1_R2

open OMA.S_wp_which_transcendental_numbers_are_exponential_periods
open MeasureTheory MeasureTheory.Measure Set

theorem measurable_domain {n : ℕ} {D : Set (Fin n → ℝ)} (hD : IsRatSemialgebraic n D) :
    MeasurableSet D := by
  have cont (p : MvPolynomial (Fin n) ℚ) :
      Continuous (fun x : Fin n → ℝ => (MvPolynomial.aeval x p : ℝ)) := by
    change Continuous (fun x => p.eval₂ (algebraMap ℚ ℝ) x)
    simp_rw [MvPolynomial.eval₂_eq_eval_map]
    exact MvPolynomial.continuous_eval _
  obtain ⟨F,he⟩ := hD
  have eq : D = ⋃ S ∈ F,
      (⋂ p ∈ S.1, {x | 0 ≤ MvPolynomial.aeval x p}) ∩
      (⋂ p ∈ S.2, {x | 0 < MvPolynomial.aeval x p}) := by
    rw [he]
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_iInter,exists_prop]
  rw [eq]
  apply MeasurableSet.biUnion F.countable_toSet
  intro S _
  apply MeasurableSet.inter
  · exact MeasurableSet.biInter S.1.countable_toSet fun p _ =>
      (isClosed_le continuous_const (cont p)).measurableSet
  · exact MeasurableSet.biInter S.2.countable_toSet fun p _ =>
      (isOpen_lt continuous_const (cont p)).measurableSet

private theorem cut (a b t : ℝ) (ht : 0 < t) :
    t < max (a / b) 0 ↔ 0 < a*b-t*b^2 := by
  rw [lt_max_iff, or_iff_left (not_lt_of_ge ht.le), sub_pos]
  by_cases hb : b = 0
  · simp [hb,not_lt_of_ge ht.le]
  have h : a/b*b^2 = a*b := by field_simp
  rw [← h, mul_lt_mul_iff_left₀ (sq_pos_of_ne_zero hb)]

theorem graph_domain {n : ℕ} {D : Set (Fin n → ℝ)} (hD : IsRatSemialgebraic n D)
    (A B : MvPolynomial (Fin n) ℚ) (i : Fin (n+1)) :
    IsRatSemialgebraic (n+1) {z : Fin (n+1) → ℝ |
      z ∘ i.succAbove ∈ D ∧ 0 < z i ∧
      z i < max (MvPolynomial.aeval (z ∘ i.succAbove) A /
        MvPolynomial.aeval (z ∘ i.succAbove) B) 0} := by
  classical
  let lift := MvPolynomial.rename (R := ℚ) i.succAbove
  let X : MvPolynomial (Fin (n+1)) ℚ := MvPolynomial.X i
  let Q := lift A * lift B - X * lift B ^ 2
  obtain ⟨F,hF⟩ := hD
  refine ⟨F.image (fun S => (S.1.image lift,insert X (insert Q (S.2.image lift)))),?_⟩
  ext z
  have hX : (MvPolynomial.aeval z X : ℝ) = z i := MvPolynomial.aeval_X _ _
  have hQ : (MvPolynomial.aeval z Q : ℝ) =
      MvPolynomial.aeval (z ∘ i.succAbove) A * MvPolynomial.aeval (z ∘ i.succAbove) B -
        z i * (MvPolynomial.aeval (z ∘ i.succAbove) B)^2 := by
    simp only [Q,map_sub,map_mul,map_pow,hX,lift,MvPolynomial.aeval_rename]
  rw [hF]
  simp only [mem_ofPred_eq, Finset.exists_mem_image, Finset.forall_mem_image,
    Finset.forall_mem_insert,hX,hQ,lift,MvPolynomial.aeval_rename]
  constructor
  · rintro ⟨⟨S,hS,hp,hq⟩,ht,ha⟩
    exact ⟨S,hS,hp,ht,(cut _ _ _ ht).mp ha,hq⟩
  · rintro ⟨S,hS,hp,ht,ha,hq⟩
    exact ⟨⟨S,hS,hp,hq⟩,ht,(cut _ _ _ ht).mpr ha⟩

theorem positive_volume {n : ℕ} {D : Set (Fin n → ℝ)} (hD : IsRatSemialgebraic n D)
    (A B : MvPolynomial (Fin n) ℚ)
    (hi : IntegrableOn (fun x : Fin n → ℝ => MvPolynomial.aeval x A /
      MvPolynomial.aeval x B) D volume) :
    ∃ U : Set (Fin (n+1) → ℝ), IsRatSemialgebraic (n+1) U ∧ volume U ≠ ⊤ ∧
      volume.real U = ∫ x in D, max (MvPolynomial.aeval x A / MvPolynomial.aeval x B) 0 := by
  let g (x : Fin n → ℝ) := max (MvPolynomial.aeval x A / MvPolynomial.aeval x B : ℝ) 0
  have hg : IntegrableOn g D volume := Integrable.pos_part hi
  let e : (Fin (n+1) → ℝ) ≃ᵐ (Fin n → ℝ) × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).trans MeasurableEquiv.prodComm
  have he : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_swap.comp (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)
  let U := e ⁻¹' regionBetween (fun _ => 0) g D
  have hv : volume U = ENNReal.ofReal (∫ x in D, g x) := by
    unfold U
    rw [he.measure_preimage_emb e.measurableEmbedding]
    simpa only [Pi.sub_apply,sub_zero] using volume_regionBetween_eq_integral integrableOn_zero hg
      (measurable_domain hD) (fun x _ => le_max_right _ _)
  refine ⟨U,graph_domain hD A B 0,?_,?_⟩
  · rw [hv]
    exact ENNReal.ofReal_ne_top
  · rw [measureReal_def,hv,ENNReal.toReal_ofReal]
    exact integral_nonneg (fun x => le_max_right _ _)

theorem period_difference {a : ℝ} (ha : IsPeriod a) :
    ∃ (n : ℕ) (U V : Set (Fin (n+1) → ℝ)),
      IsRatSemialgebraic (n+1) U ∧ IsRatSemialgebraic (n+1) V ∧
      volume U ≠ ⊤ ∧ volume V ≠ ⊤ ∧ a = volume.real U - volume.real V := by
  obtain ⟨n,D,A,B,hD,_,hi,he⟩ := ha
  let f (x : Fin n → ℝ) := (MvPolynomial.aeval x A / MvPolynomial.aeval x B : ℝ)
  have hf : Integrable f (volume.restrict D) := hi
  have hfn : (fun x : Fin n → ℝ => MvPolynomial.aeval x (-A) / MvPolynomial.aeval x B) =
      fun x => -f x := by
    ext x
    simp only [f,map_neg,neg_div]
  obtain ⟨U,hU,hUf,hu⟩ := positive_volume hD A B hi
  obtain ⟨V,hV,hVf,hv⟩ := positive_volume hD (-A) B (by rw [hfn]; exact hf.neg)
  refine ⟨n,U,V,hU,hV,hUf,hVf,?_⟩
  rw [hu,hv,←he]
  simp only [map_neg,neg_div]
  rw [← integral_sub hf.pos_part hf.neg_part]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change f x = max (f x) 0 - max (-f x) 0
  rcases le_total 0 (f x) with h|h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

open Polynomial in
theorem inverse_obstruction {x : ℝ} (hx : x ≠ 0) (ht : Transcendental ℚ x) :
    ¬ IsIntegral (Algebra.adjoin ℚ ({x} : Set ℝ)) x⁻¹ := by
  let R := Algebra.adjoin ℚ ({x} : Set ℝ)
  let t : R := ⟨x,Algebra.self_mem_adjoin_singleton ℚ x⟩
  change ¬ IsIntegral R x⁻¹
  rintro ⟨p,hm,hp⟩
  let := invertibleOfNonzero (inv_ne_zero hx)
  have rev := (eval₂_reverse_eq_zero_iff (algebraMap R ℝ) x⁻¹ p).mpr hp
  rw [invOf_eq_inv,inv_inv,← aeval_def] at rev
  have eq : x * aeval x p.reverse.divX + 1 = 0 := by
    have hd := congrArg (aeval x : Polynomial R →ₐ[R] ℝ) (X_mul_divX_add p.reverse)
    rw [map_add,map_mul,aeval_X,coeff_zero_reverse,hm.leadingCoeff,C_1,map_one,rev] at hd
    exact hd
  have mem : aeval x p.reverse.divX ∈ R := by
    change aeval (algebraMap R ℝ t) p.reverse.divX ∈ R
    rw [aeval_algebraMap_apply_eq_algebraMap_eval]
    exact (p.reverse.divX.eval t).property
  obtain ⟨g,hg⟩ := Algebra.adjoin_mem_exists_aeval ℚ x mem
  have hzero : (X*g + 1 : Polynomial ℚ) = 0 := by
    apply (transcendental_iff.mp ht)
    rw [map_add,map_mul,aeval_X,map_one,hg]
    exact eq
  have h := congrArg (eval (0 : ℚ)) hzero
  norm_num at h

/-- Geometric realization of a positive difference of finite volumes by one compact domain. -/
def H1 : Prop := ∀ (n : ℕ) (U V : Set (Fin (n+1) → ℝ)),
    IsRatSemialgebraic (n+1) U → IsRatSemialgebraic (n+1) V →
    volume U ≠ ⊤ → volume V ≠ ⊤ → volume.real V < volume.real U →
    ∃ (d : ℕ) (K : Set (Fin d → ℝ)), IsRatSemialgebraic d K ∧ IsCompact K ∧
      volume.real K = volume.real U - volume.real V

/-- The integrality conjecture only concerns compact volumes algebraic over ℚ(π). -/
def H2 : Prop := ∀ (d : ℕ) (K : Set (Fin d → ℝ)), IsRatSemialgebraic d K → IsCompact K →
    Transcendental ℚ (volume.real K) →
    IsAlgebraic (Algebra.adjoin ℚ ({Real.pi} : Set ℝ)) (volume.real K) →
    IsIntegral (Algebra.adjoin ℚ ({Real.pi} : Set ℝ)) (volume.real K)

/-- The transcendence theorem, separated from both period-theoretic hypotheses. -/
def H3 : Prop := Transcendental ℚ Real.pi

-- Rational scaling uses the numerator construction from the parent reduction
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-which-transcendental-numbers-are-exponential-periods.R1.lean
private theorem normalize (q : ℚ) (hq : q ≠ 0) (h : IsPeriod ((q : ℝ) / Real.pi)) :
    IsPeriod Real.pi⁻¹ := by
  obtain ⟨n,D,A,B,hD,hB,hi,he⟩ := h
  have iden : (fun x : Fin n → ℝ => MvPolynomial.aeval x (MvPolynomial.C q⁻¹ * A) /
      MvPolynomial.aeval x B) =
      fun x => (q : ℝ)⁻¹ * (MvPolynomial.aeval x A / MvPolynomial.aeval x B) := by
    funext x
    rw [map_mul,MvPolynomial.aeval_C,mul_div_assoc]
    change ((q⁻¹ : ℚ) : ℝ) * _ = _
    rw [Rat.cast_inv]
  refine ⟨n,D,MvPolynomial.C q⁻¹ * A,B,hD,hB,?_,?_⟩
  · rw [iden]
    exact hi.const_mul _
  · rw [iden,integral_const_mul,he,← mul_div_assoc,inv_mul_cancel₀,one_div]
    exact_mod_cast hq

theorem main : H1 → H2 → H3 →
    OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1.H1 := by
  intro h1 h2 h3 _ q hq hqpi
  obtain ⟨n,U,V,hU,hV,hUf,hVf,he⟩ := period_difference (normalize q hq hqpi)
  have hlt : volume.real V < volume.real U := sub_pos.mp (he ▸ inv_pos.mpr Real.pi_pos)
  obtain ⟨d,K,hK,hc,hv⟩ := h1 n U V hU hV hUf hVf hlt
  have halg : IsAlgebraic (Algebra.adjoin ℚ ({Real.pi} : Set ℝ)) Real.pi :=
    isAlgebraic_algebraMap (⟨Real.pi,Algebra.self_mem_adjoin_singleton ℚ Real.pi⟩ :
      Algebra.adjoin ℚ ({Real.pi} : Set ℝ))
  have hint := h2 d K hK hc
  rw [hv,← he] at hint
  have ht : Transcendental ℚ (Real.pi⁻¹) := by
    intro h
    exact h3 (IsAlgebraic.inv_iff.mp h)
  exact inverse_obstruction Real.pi_ne_zero h3 (hint ht halg.inv)

end OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1_H1_R2
