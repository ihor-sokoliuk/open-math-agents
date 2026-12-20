import OMAReductions.R_wpc_exponential_closedness_R2_H2_R1

/-!
Credit: @ihor-sokoliuk. Reduce the higher-dimensional problem to bounded
polynomial tests on Gaussian rational vectors. The Taylor order and the
test vector may depend on the accuracy. The bound on the vector must not.
-/

namespace OMA.R_wpc_exponential_closedness_R2_H2_R1_H2_R1

open OMA.S_wpc_exponential_closedness MvPolynomial Filter Topology

/-- A finite system of polynomial inequalities for each choice of k, m and R.
No exponential occurs. The generator coefficients are still complex. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ S : Finset (PolyRing n),
    let I := Ideal.span (S : Set (PolyRing n))
    I.IsPrime →
    (∏ i : Fin n, X (Sum.inr i)) ∉ I →
    (∀ i : Fin n, X (Sum.inr i) ∉ I) →
    IsAdditivelyFree I → IsMultiplicativelyFree I → IsRotund I →
    (∀ s : Finset (Fin n),
      let f : Fin n → Fin n ⊕ Fin n := fun i => if i ∈ s then Sum.inr i else Sum.inl i
      (I.comap (rename f)).map (rename f) ≠ I) →
    ∃ R : ℕ, ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ ∃ q : Fin n → ℚ × ℚ,
      let z := fun i => ((q i).1 : ℂ) + (q i).2 * Complex.I
      ‖z‖ ≤ R ∧ ∀ p ∈ S,
        ‖eval (Sum.elim z (fun i => ∑ j ∈ Finset.range m,
          z i ^ j / (j.factorial : ℂ))) p‖ < 1 / ((k : ℝ) + 1)

/-- Taylor convergence along moving arguments and arbitrary cofinal orders. -/
def H2 : Prop :=
  ∀ (u : ℕ → ℂ) (a : ℂ) (m : ℕ → ℕ),
    Tendsto u atTop (𝓝 a) → Tendsto m atTop atTop →
    Tendsto (fun k => ∑ j ∈ Finset.range (m k), u k ^ j / (j.factorial : ℂ))
      atTop (𝓝 (Complex.exp a))

lemma eval_limit (series : H2) {n : ℕ} (p : PolyRing n)
    (u : ℕ → Fin n → ℂ) (a : Fin n → ℂ) (m : ℕ → ℕ)
    (hu : Tendsto u atTop (𝓝 a)) (hm : Tendsto m atTop atTop) :
    Tendsto (fun k => eval (Sum.elim (u k) (fun i =>
      ∑ j ∈ Finset.range (m k), u k i ^ j / (j.factorial : ℂ))) p) atTop
      (𝓝 (eval (Sum.elim a (fun i => Complex.exp (a i))) p)) := by
  have coords : Tendsto (fun k => Sum.elim (u k) (fun i =>
      ∑ j ∈ Finset.range (m k), u k i ^ j / (j.factorial : ℂ))) atTop
      (𝓝 (Sum.elim a (fun i => Complex.exp (a i)))) := by
    apply tendsto_pi_nhds.mpr
    rintro (i | i)
    · exact tendsto_pi_nhds.mp hu i
    · exact series (fun k => u k i) (a i) m (tendsto_pi_nhds.mp hu i) hm
  exact ((MvPolynomial.continuous_eval p).tendsto _).comp coords

/-- Bounded approximate zeros force an exact common zero. No geometric
conditions on the ideal are required. -/
lemma compact_lift (series : H2) {n : ℕ} (S : Finset (PolyRing n)) (R : ℕ)
    (u : ℕ → Fin n → ℂ) (m : ℕ → ℕ) (hm : ∀ k, k ≤ m k)
    (bound : ∀ k, ‖u k‖ ≤ R)
    (approx : ∀ k, ∀ p ∈ S, ‖eval (Sum.elim (u k) (fun i =>
      ∑ j ∈ Finset.range (m k), u k i ^ j / (j.factorial : ℂ))) p‖ < 1 / ((k : ℝ) + 1)) :
    ∃ a : Fin n → ℂ, ‖a‖ ≤ R ∧ ∀ p ∈ Ideal.span (S : Set (PolyRing n)),
      eval (Sum.elim a (fun i => Complex.exp (a i))) p = 0 := by
  have inBall (k) : u k ∈ Metric.closedBall (0 : Fin n → ℂ) (R : ℝ) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using bound k
  obtain ⟨a, ha, φ, mono, lim⟩ := (isCompact_closedBall _ _).tendsto_subseq inBall
  refine ⟨a, by simpa only [Metric.mem_closedBall, dist_zero_right] using ha, ?_⟩
  have hm' : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have van : Ideal.span (S : Set (PolyRing n)) ≤
      RingHom.ker (eval (Sum.elim a (fun i => Complex.exp (a i)))) := by
    apply Ideal.span_le.mpr
    intro p hp
    have h := (eval_limit series p (u ∘ φ) a (m ∘ φ) lim
      (hm'.comp mono.tendsto_atTop)).norm
    have ht : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp mono.tendsto_atTop
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' h ht
      (fun k => (approx (φ k) p hp).le))
  exact fun _ hp => van hp

/-- Approximations by Gaussian rational vectors suffice even for systems
with arbitrary complex coefficients. -/
lemma rational_vectors {n : ℕ} (a : Fin n → ℂ) :
    ∃ q : ℕ → Fin n → ℚ × ℚ,
      Tendsto (fun k i => ((q k i).1 : ℂ) + (q k i).2 * Complex.I) atTop (𝓝 a) := by
  have approx (x : ℝ) : ∃ r : ℕ → ℚ, Tendsto (fun k => (r k : ℝ)) atTop (𝓝 x) := by
    obtain ⟨r, _, _, hr⟩ :=
      Rat.denseRange_cast.exists_seq_strictMono_tendsto Rat.cast_strictMono.monotone x
    exact ⟨r, hr⟩
  choose r hr using fun i => approx (a i).re
  choose s hs using fun i => approx (a i).im
  refine ⟨fun k i => (r i k, s i k), tendsto_pi_nhds.mpr (fun i => ?_)⟩
  have h := ((Complex.continuous_ofReal.tendsto _).comp (hr i)).add
    (((Complex.continuous_ofReal.tendsto _).comp (hs i)).mul_const Complex.I)
  simpa only [Function.comp_def, Complex.ofReal_ratCast, Complex.re_add_im] using h

/-- The polynomial tests are necessary as well. Every integral radius
strictly above the norm of a common graph zero works for every accuracy. -/
lemma rational_tests (series : H2) {n : ℕ} (S : Finset (PolyRing n)) (a : Fin n → ℂ)
    (zero : ∀ p ∈ S, eval (Sum.elim a (fun i => Complex.exp (a i))) p = 0)
    (R : ℕ) (hR : ‖a‖ < R) :
    ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ ∃ q : Fin n → ℚ × ℚ,
      let z := fun i => ((q i).1 : ℂ) + (q i).2 * Complex.I
      ‖z‖ ≤ R ∧ ∀ p ∈ S,
        ‖eval (Sum.elim z (fun i => ∑ j ∈ Finset.range m,
          z i ^ j / (j.factorial : ℂ))) p‖ < 1 / ((k : ℝ) + 1) := by
  obtain ⟨q, lim⟩ := rational_vectors a
  let u := fun m i => ((q m i).1 : ℂ) + (q m i).2 * Complex.I
  intro k
  have bound : ∀ᶠ m in atTop, ‖u m‖ ≤ R := lim.norm.eventually (ge_mem_nhds hR)
  have good : ∀ᶠ m in atTop, ∀ p ∈ S,
      ‖eval (Sum.elim (u m) (fun i =>
        ∑ j ∈ Finset.range m, u m i ^ j / (j.factorial : ℂ))) p‖ < 1 / ((k : ℝ) + 1) := by
    apply (eventually_all_finset S).mpr
    intro p hp
    have h := (eval_limit series p u a id lim tendsto_id).norm
    rw [zero p hp, norm_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
  obtain ⟨m, mk, b, g⟩ := ((eventually_ge_atTop k).and (bound.and good)).exists
  exact ⟨m, mk, q m, b, g⟩

theorem main : H1 → H2 → OMA.R_wpc_exponential_closedness_R2_H2_R1.H2 := by
  intro tests series n hn I prime prod coords add mul rot mixed
  obtain ⟨S, hS⟩ := Ideal.fg_of_isNoetherianRing I
  have test := tests n hn S
  dsimp only at test
  rw [hS] at test
  obtain ⟨R, hR⟩ := test prime prod coords add mul rot mixed
  choose m hm q hq using hR
  let u := fun k i => ((q k i).1 : ℂ) + (q k i).2 * Complex.I
  obtain ⟨a, _, ha⟩ := compact_lift series S R u m hm
    (fun k => (hq k).1) (fun k => (hq k).2)
  rw [hS] at ha
  exact ⟨a, ha⟩

end OMA.R_wpc_exponential_closedness_R2_H2_R1_H2_R1
