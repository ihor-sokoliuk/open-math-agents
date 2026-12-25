import OMAReductions.R_mo_455308_R1
import Mathlib

/-!
# Joint differentiability and the higher regularity step for MO 455308

Credit: @ihor-sokoliuk

H1 retains the dimension-local solvability assumption and the concrete
solution fields. Only positive orders of the first derivative fields remain.
H2 is a calculus result for an arbitrary spatial set and convex time set.
-/

namespace OMA.R_mo_455308_R1_H2_R1

open OMA.S_mo_455308 Set Filter
open scoped ContDiff Topology

/-- Higher regularity of the given gradient and time derivative.
The order of the original solution in the parent is k + 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    let H : ∀ {E : Type} [PseudoMetricSpace E], Set (Point n × ℝ) → (Point n × ℝ → E) → Prop :=
      fun Q f =>
        ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Q, ∀ w ∈ Q, dist (f z) (f w) ≤
          K * (dist z.1 w.1 ^ (1/2:ℝ) + dist z.2 w.2 ^ (1/4:ℝ))
    let J := fun (U : Set (Point n)) (a b : ℝ) (A : Coefficients n) (F v τ : ScalarField n)
        (g : Point n × ℝ → Point n →L[ℝ] ℝ) (h : Point n × ℝ → Point n →L[ℝ] Point n →L[ℝ] ℝ) =>
      let Q := closure U ×ˢ Icc a b
      H Q v ∧ H Q g ∧ H Q h ∧ H Q τ ∧
      (∀ z ∈ Q, HasFDerivWithinAt (fun x => v (x,z.2)) (g z) (closure U) z.1 ∧
        HasFDerivWithinAt (fun x => g (x,z.2)) (h z) (closure U) z.1 ∧
        HasDerivWithinAt (fun t => v (z.1,t)) (τ z) (Icc a b) z.2 ∧
        τ z + (-(∑ i, ∑ j, A.a i j z * h z (Pi.single j 1) (Pi.single i 1)) +
          (∑ i, A.b i z * g z (Pi.single i 1)) + A.c z * v z) = F z) ∧
      (∀ x ∈ frontier U, ∀ t ∈ Icc a b, v (x,t) = 0) ∧ ∀ x ∈ closure U, v (x,a) = 0
    (∀ (U : Set (Point n)) (a b : ℝ), IsOpen U → Bornology.IsBounded U → SmoothBoundary U → a < b →
      ∀ A F Q, Q = closure U ×ˢ Icc a b → UniformlyParabolic A Q → (∀ i j, A.a i j = A.a j i) →
      (∀ i j, H Q (A.a i j)) → (∀ i, H Q (A.b i)) → H Q A.c → H Q F →
      (∀ x ∈ frontier U, F (x,a) = 0) → ∃ v τ g h, J U a b A F v τ g h) →
    ∀ (U : Set (Point n)) (a b : ℝ), IsOpen U → Bornology.IsBounded U → SmoothBoundary U →
    ∀ (k : ℕ) A F v τ g h, 1 ≤ k → J U a b A F v τ g h →
      (∀ i j, A.a i j = A.a j i) → UniformlyParabolic A (closure U ×ˢ Icc a b) →
      let Q := closure U ×ˢ Icc a b
      let C := fun f : ScalarField n => ContDiffOn ℝ ((k+2:ℕ) : ℕ∞ω) f
      (∀ i j, C (A.a i j) Q) → (∀ i, C (A.b i) Q) → C A.c Q → C F Q →
      ContDiffOn ℝ (k : ℕ∞ω) g (closure U ×ˢ Ioo a b) ∧
      ContDiffOn ℝ (k : ℕ∞ω) τ (closure U ×ˢ Ioo a b)

/-- Continuous derivatives of order m of both partial fields suffice on
a product even without unique differentiability of the spatial set. -/
def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (T : Set ℝ), Convex ℝ T →
  ∀ (v : E × ℝ → ℝ) (g : E × ℝ → E →L[ℝ] ℝ) (τ : E × ℝ → ℝ) (m : ℕ),
    (∀ z ∈ s ×ˢ T, HasFDerivWithinAt (fun x => v (x,z.2)) (g z) s z.1 ∧
      HasDerivWithinAt (fun t => v (z.1,t)) (τ z) T z.2) →
    ContDiffOn ℝ (m : ℕ∞ω) g (s ×ˢ T) → ContDiffOn ℝ (m : ℕ∞ω) τ (s ×ˢ T) →
    ContDiffOn ℝ ((m+1 : ℕ) : ℕ∞ω) v (s ×ˢ T)

-- Credit: @magician-blue (adapted from ParabolicHolderOn.continuousOn).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bc2337d23117eac3830db5bf55dd2dfbfd7ea460/reductions/mo-455308.R1.lean
lemma holder_continuous {n : ℕ} {E : Type} [PseudoMetricSpace E]
    {Q : Set (Point n × ℝ)} {f : Point n × ℝ → E}
    (hf : ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Q, ∀ w ∈ Q, dist (f z) (f w) ≤
      K * (dist z.1 w.1 ^ (1/2:ℝ) + dist z.2 w.2 ^ (1/4:ℝ))) : ContinuousOn f Q := by
  obtain ⟨K, _, hK⟩ := hf
  intro z hz
  let M := fun w : Point n × ℝ =>
    K * (dist w.1 z.1 ^ (1/2:ℝ) + dist w.2 z.2 ^ (1/4:ℝ))
  have hC : Continuous M := by
    exact continuous_const.mul
      (((continuous_fst.dist continuous_const).rpow_const fun _ => Or.inr (by norm_num)).add
       ((continuous_snd.dist continuous_const).rpow_const fun _ => Or.inr (by norm_num)))
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hC.continuousAt (x := z)) ε hε
  refine ⟨δ, hδ, fun w hw hd => (hK w hw z hz).trans_lt ?_⟩
  have hz0 : M z = 0 := by simp [M]
  change M w < ε
  exact (le_abs_self _).trans_lt (by simpa only [hz0, Real.dist_eq, sub_zero] using h hd)

/-- The first order case holds even at both time endpoints. It only
uses continuity of the supplied partial fields. -/
lemma first_order (hjoint : H2) {n : ℕ} {s : Set (Point n)} {a b : ℝ}
    {v τ : ScalarField n} {g : Point n × ℝ → Point n →L[ℝ] ℝ}
    (hd : ∀ z ∈ s ×ˢ Icc a b, HasFDerivWithinAt (fun x => v (x,z.2)) (g z) s z.1 ∧
      HasDerivWithinAt (fun t => v (z.1,t)) (τ z) (Icc a b) z.2)
    (hg : ContinuousOn g (s ×ˢ Icc a b)) (ht : ContinuousOn τ (s ×ˢ Icc a b)) :
    ContDiffOn ℝ 1 v (s ×ˢ Icc a b) := by
  simpa using hjoint _ s _ (convex_Icc a b) v g τ 0 hd
    (by simpa using hg) (by simpa using ht)

theorem main : H1 → H2 → OMA.R_mo_455308_R1.H2 := by
  intro hreg hjoint n hn H hH S hS hsolve U a b ho hbdy hs m r A F v Q hr hQ hv
    hsym hpar ha hb hc hF
  subst r Q
  obtain ⟨τ, g, h, _, rfl, hv, hg, hh, ht, hd, hbd, hi⟩ := (hS U a b A F v).mp hv
  have hpart : ∀ z ∈ closure U ×ˢ Icc a b,
      HasFDerivWithinAt (fun x => v (x,z.2)) (g z) (closure U) z.1 ∧
      HasDerivWithinAt (fun t => v (z.1,t)) (τ z) (Icc a b) z.2 :=
    fun z hz => ⟨(hd z hz).1, (hd z hz).2.2.1⟩
  have hsub : closure U ×ˢ Ioo a b ⊆ closure U ×ˢ Icc a b :=
    Set.prod_mono Subset.rfl Ioo_subset_Icc_self
  by_cases hm : m ≤ 1
  · have h1 := first_order hjoint hpart (holder_continuous ((hH _ _ _).mp hg))
      (holder_continuous ((hH _ _ _).mp ht))
    exact (h1.of_le (by exact_mod_cast hm)).mono hsub
  cases m with
  | zero => omega
  | succ k =>
    have hfields : ContDiffOn ℝ (k : ℕ∞ω) g (closure U ×ˢ Ioo a b) ∧
        ContDiffOn ℝ (k : ℕ∞ω) τ (closure U ×ˢ Ioo a b) := by
      refine hreg n hn ?_ U a b ho hbdy hs k A F v τ g h (by omega) ?_ hsym hpar ha hb hc hF
      · intro W c d hW hWb hWs hcd B G R hR hB hsB haB hbB hcB hG hz
        subst R
        obtain ⟨w, hw⟩ := hsolve W c d hW hWb hWs hcd B G _ rfl hB hsB
          (fun i j => (hH _ _ _).mpr (haB i j)) (fun i => (hH _ _ _).mpr (hbB i))
          ((hH _ _ _).mpr hcB) ((hH _ _ _).mpr hG) hz
        obtain ⟨σ, p, l, _, rfl, hw, hp, hl, hσ, hj, hδ, h0⟩ := (hS W c d B G w).mp hw
        exact ⟨w, σ, p, l, (hH _ _ _).mp hw, (hH _ _ _).mp hp, (hH _ _ _).mp hl,
          (hH _ _ _).mp hσ, hj, hδ, h0⟩
      · exact ⟨(hH _ _ _).mp hv, (hH _ _ _).mp hg, (hH _ _ _).mp hh, (hH _ _ _).mp ht,
          hd, hbd, hi⟩
    refine hjoint _ _ _ (convex_Ioo a b) v g τ k ?_ hfields.1 hfields.2
    intro z hz
    have hp := hpart z (hsub hz)
    exact ⟨hp.1, hp.2.mono Ioo_subset_Icc_self⟩

end OMA.R_mo_455308_R1_H2_R1

