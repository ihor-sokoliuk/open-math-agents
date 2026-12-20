import OMAReductions.R_mo_383481_R1

/-!
Credit: @ihor-sokoliuk. Test the empirical measures on a countable family
of continuous ramps. Compactness gives a subsequence, and the scalar Cauchy
property together with separation promotes this to a full weak limit.
-/

namespace OMA.R_mo_383481_R1_H1_R2

open Filter MeasureTheory Set
open scoped Topology ENNReal

/-- Scalar Cauchy tests only. Each ramp is one to the left of q, decreases
linearly to zero on [q,q+1/k] for positive k, and is zero thereafter. -/
def H1 : Prop :=
  let z (p : ℕ) : ℝ := if p = 2 then 1 else Real.log (orderOf (2 : ZMod p) : ℝ) / Real.log p
  ∀ q : ℚ, ∀ k : ℕ, CauchySeq (fun x : ℕ =>
    (∑ p ∈ (max x 2).primesLE, max 0 (min 1 (1 - (k : ℝ)*(z p - (q : ℝ))))) /
      ((max x 2).primeCounting : ℝ))

/-- The countable tests separate probability measures on the entire real line. -/
def H2 : Prop :=
  ∀ μ ν : ProbabilityMeasure ℝ,
    (∀ q : ℚ, ∀ k : ℕ,
      (∫ x, max 0 (min 1 (1 - (k : ℝ)*(x - (q : ℝ)))) ∂(μ : Measure ℝ)) =
      (∫ x, max 0 (min 1 (1 - (k : ℝ)*(x - (q : ℝ)))) ∂(ν : Measure ℝ))) → μ = ν

lemma ramp (q : ℚ) (k : ℕ) :
    ∃ f : BoundedContinuousFunction ℝ ℝ,
      ∀ x, f x = max 0 (min 1 (1 - (k : ℝ)*(x - (q : ℝ)))) := by
  let f : C(ℝ, ℝ) := ⟨fun x => max 0 (min 1 (1 - (k : ℝ)*(x - (q : ℝ)))), by fun_prop⟩
  have bounds (x) : 0 ≤ f x ∧ f x ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have dist (x y) : dist (f x) (f y) ≤ 1 := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [bounds x, bounds y]
  exact ⟨BoundedContinuousFunction.mkOfBound f 1 dist, fun _ => rfl⟩

lemma ramp_limit {ν : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : Tendsto ν atTop (𝓝 μ)) (q : ℚ) (k : ℕ) :
    Tendsto (fun n => ∫ x, max 0 (min 1 (1 - (k : ℝ)*(x - (q : ℝ)))) ∂(ν n : Measure ℝ))
      atTop (𝓝 (∫ x, max 0 (min 1 (1 - (k : ℝ)*(x - (q : ℝ)))) ∂(μ : Measure ℝ))) := by
  obtain ⟨f, hf⟩ := ramp q k
  simpa only [hf] using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f

/-- The tight case. Different tests need no common rate of convergence. -/
lemma tight_criterion (sep : H2) (ν : ℕ → ProbabilityMeasure ℝ)
    (tight : IsTightMeasureSet {(ν n : Measure ℝ) | n}) :
    (∃ μ, Tendsto ν atTop (𝓝 μ)) ↔
      ∀ q : ℚ, ∀ k : ℕ, CauchySeq (fun n =>
        ∫ x, max 0 (min 1 (1 - (k : ℝ)*(x - (q : ℝ)))) ∂(ν n : Measure ℝ)) := by
  constructor
  · rintro ⟨μ, lim⟩ q k
    exact (ramp_limit lim q k).cauchySeq
  intro tests
  have compact : IsCompact (closure (range ν)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa using tight)
  have mem (n) : ν n ∈ closure (range ν) := subset_closure (mem_range_self n)
  obtain ⟨μ, _, φ, inc, lim⟩ := compact.tendsto_subseq mem
  refine ⟨μ, tendsto_of_subseq_tendsto ?_⟩
  intro u hu
  obtain ⟨ρ, _, ψ, inc', lim'⟩ := compact.tendsto_subseq (fun n => mem (u n))
  have same : ρ = μ := by
    apply sep
    intro q k
    have full := tendsto_nhds_of_cauchySeq_of_subseq (tests q k)
      inc.tendsto_atTop (ramp_limit lim q k)
    exact tendsto_nhds_unique (ramp_limit lim' q k) (full.comp (hu.comp inc'.tendsto_atTop))
  subst ρ
  exact ⟨ψ, lim'⟩

lemma compact_criterion (sep : H2) (ν : ℕ → ProbabilityMeasure ℝ)
    (support : ∀ n, (ν n : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0) :
    (∃ μ, Tendsto ν atTop (𝓝 μ)) ↔
      ∀ q : ℚ, ∀ k : ℕ, CauchySeq (fun n =>
        ∫ x, max 0 (min 1 (1 - (k : ℝ)*(x - (q : ℝ)))) ∂(ν n : Measure ℝ)) := by
  apply tight_criterion sep ν
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε _
  refine ⟨Icc 0 1, isCompact_Icc, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (support n).le.trans bot_le

lemma log_ratio {a b : ℕ} (hb : 1 < b) (h : a ≤ b) :
    Real.log (a : ℝ) / Real.log b ∈ Icc (0 : ℝ) 1 := by
  have pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast hb)
  refine ⟨div_nonneg (Real.log_natCast_nonneg _) pos.le, (div_le_one pos).mpr ?_⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using pos.le
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

/-- Weak convergence also implies every one of the proposed Cauchy tests. -/
lemma necessary (h : OMA.R_mo_383481_R1.H1) : H1 := by
  obtain ⟨μ, lim⟩ := h
  unfold H1
  dsimp only
  intro q k
  obtain ⟨f, hf⟩ := ramp q k
  have test := (lim f).cauchySeq
  simpa only [hf] using test

theorem main : H1 → H2 → OMA.R_mo_383481_R1.H1 := by
  intro tests sep
  let z := fun p : ℕ => if p = 2 then (1 : ℝ) else Real.log (orderOf (2 : ZMod p) : ℝ) / Real.log p
  have bound (p : ℕ) (hp : p.Prime) : z p ∈ Icc (0 : ℝ) 1 := by
    have : NeZero p := ⟨hp.ne_zero⟩
    unfold z
    split
    · simp
    apply log_ratio hp.one_lt
    simpa only [ZMod.card] using (orderOf_le_card_univ (x := (2 : ZMod p)))
  choose ν hν using OMA.R_mo_383481_R1.empirical_exists
  have support (n) : (ν n : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [hν n, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
    suffices (∑ p ∈ (max n 2).primesLE, Measure.dirac (z p) (Icc (0 : ℝ) 1)ᶜ) = 0 by
      exact mul_eq_zero_of_right _ this
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    exact indicator_of_notMem (notMem_compl_iff.mpr (bound p (Nat.mem_primesLE.mp hp).2)) _
  have check : ∀ q : ℚ, ∀ k : ℕ, CauchySeq (fun n =>
      ∫ x, max 0 (min 1 (1 - (k : ℝ)*(x - (q : ℝ)))) ∂(ν n : Measure ℝ)) := by
    intro q k
    obtain ⟨f, hf⟩ := ramp q k
    have eq (n) := OMA.R_mo_383481_R1.integral_empirical (hν n) f
    simp only [hf] at eq
    simp_rw [eq]
    exact tests q k
  obtain ⟨μ, lim⟩ := (compact_criterion sep ν support).mpr check
  refine ⟨μ, fun f => ?_⟩
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim f).congr'
    (Eventually.of_forall fun n => OMA.R_mo_383481_R1.integral_empirical (hν n) f)

end OMA.R_mo_383481_R1_H1_R2
