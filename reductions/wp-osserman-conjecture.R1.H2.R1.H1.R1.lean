import OMAReductions.R_wp_osserman_conjecture_R1_H2_R1

-- Credit: @ihor-sokoliuk
-- Chart and curvature calculations adapted from
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-osserman-conjecture.R1.lean

open Manifold OMA.S_wp_osserman_conjecture
open scoped Manifold ContDiff BigOperators

namespace OMA.R_wp_osserman_conjecture_R1_H2_R1_H1_R1

/-- Reconstruction after polarization. No metric or regularity hypothesis enters here. -/
def H1 : Prop :=
  ∀ (I : Type) (T : I → I → I → I → I → ℝ),
    (∀ l i j k b, T l i j k b + T l j i k b = 0) →
    (∀ l i j k b, T l i j k b = T l k b i j) →
    (∀ l i j k b, T l i j k b + T i j l k b + T j l i k b = 0) →
    (∀ l i j k b, T l i j k b + T l i k j b + T j i l k b +
      T j i k l b + T k i l j b + T k i j l b = 0) →
    ∀ l i j k b, T l i j k b = 0

/-- Pair exchange and differential Bianchi for the lowered covariant derivative. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Model 16) M] [IsManifold (𝓡 16) ∞ M]
    (g : SmoothMetric 16 M) (p : M), ∀ x ∈ (chartAt (Model 16) p).target,
    let T := fun l i j k b : Fin 16 =>
      ∑ a, covariantCurvature (chartMetric g p) x a l i j k * chartMetric g p x a b
    (∀ l i j k b, T l i j k b = T l k b i j) ∧
    (∀ l i j k b, T l i j k b + T i j l k b + T j l i k b = 0)

/-- Finite Szabó test. Coordinate indices may repeat, so there are just 816 possible
sums of three unit coordinate vectors at each chart point. -/
def H3 : Prop := ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace (Model 16) M] [IsManifold (𝓡 16) ∞ M],
    ∀ g : SmoothMetric 16 M,
      ¬ IsFlat g →
      (¬ ∀ p : M, ∀ x ∈ (chartAt (Model 16) p).target, ∀ i j b : Fin 16,
        coordinateDerivative i (fun y => chartMetric g p y j b) x = 0) →
      (∃ P : Polynomial ℝ,
        P.Monic ∧
        P.natDegree = 16 ∧
        P.eval 0 = 0 ∧
        ∀ p : M, ∀ x ∈ (chartAt (Model 16) p).target, ∀ u : Model 16,
          (∑ i, ∑ j, u i * u j * chartMetric g p x i j) = 1 →
            (jacobi (chartMetric g p) x u).charpoly = P) →
      ∀ p : M, ∀ x ∈ (chartAt (Model 16) p).target, ∀ i b r s t : Fin 16,
        let e := fun v w : Fin 16 => if w = v then (1 : ℝ) else 0
        let u := e r + e s + e t
        (∑ l, ∑ j, ∑ k, u l * u j * u k *
          (∑ a, covariantCurvature (chartMetric g p) x a l i j k * chartMetric g p x a b)) = 0

/-- Third finite difference of a homogeneous cubic, valid also at repeated indices. -/
lemma polarize {I : Type} [Fintype I] [DecidableEq I] (A : I → I → I → ℝ)
    (diag : ∀ r s t : I,
      let e := fun i w : I => if w = i then (1 : ℝ) else 0
      let u := e r + e s + e t
      (∑ x, ∑ y, ∑ z, u x * u y * u z * A x y z) = 0)
    (l j k : I) :
    A l j k + A l k j + A j l k + A j k l + A k l j + A k j l = 0 := by
  let F := fun u v w : I → ℝ => ∑ x, ∑ y, ∑ z, u x * v y * w z * A x y z
  have a1 (u v w z : I → ℝ) : F (u + v) w z = F u w z + F v w z := by
    simp only [F, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have a2 (u v w z : I → ℝ) : F u (v + w) z = F u v z + F u w z := by
    simp only [F, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  have a3 (u v w z : I → ℝ) : F u v (w + z) = F u v w + F u v z := by
    simp only [F, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  let e := fun i t : I => if t = i then (1 : ℝ) else 0
  have vanish (x y z : I) :
      F (e x + e y + e z) (e x + e y + e z) (e x + e y + e z) = 0 := diag x y z
  have eval (x y z : I) : F (e x) (e y) (e z) = A x y z := by
    simp [F, e, ite_mul, mul_ite]
  have single (x : I) : A x x x = 0 := by
    have hx := vanish x x x
    simp only [a1, a2, a3, eval] at hx
    linarith only [hx]
  have two (x y : I) : F (e x + e y) (e x + e y) (e x + e y) = 0 := by
    have hxy := vanish x x y
    have hyx := vanish x y y
    simp only [a1, a2, a3, eval] at hxy hyx ⊢
    linarith only [hxy, hyx, single x, single y]
  have tri := vanish l j k
  have lj := two l j
  have lk := two l k
  have jk := two j k
  simp only [a1, a2, a3, eval] at tri lj lk jk
  linear_combination tri - lj - lk - jk + single l + single j + single k

/-- On the entire chart target lowering the output index loses no information.
The inverse chart derivative has the chart derivative as a left inverse. -/
lemma metric_kernel {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothMetric n M) (p : M) (x : Model n) (hx : x ∈ (chartAt (Model n) p).target)
    (c : Fin n → ℝ) (h : ∀ b, (∑ a, c a * chartMetric g p x a b) = 0)
    (a : Fin n) : c a = 0 := by
  let e := chartAt (Model n) p
  have hdiff_symm : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm x :=
    (contMDiffOn_chart_symm (H := Model n) (I := 𝓡 n) (x := p)).mdifferentiableOn one_ne_zero
      |>.mdifferentiableAt (e.open_target.mem_nhds hx)
  have hdiff_e : MDifferentiableAt (𝓡 n) (𝓡 n) e (e.symm x) :=
    (contMDiffOn_chart (H := Model n) (I := 𝓡 n) (x := p)).mdifferentiableOn one_ne_zero
      |>.mdifferentiableAt (e.open_source.mem_nhds (e.map_target hx))
  have hcomp_ev : (e ∘ e.symm) =ᶠ[nhds x] id := by
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    exact e.right_inv hy
  have hmf_comp :
      mfderiv (𝓡 n) (𝓡 n) (e ∘ e.symm) x = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) x) := by
    rw [hcomp_ev.mfderiv_eq, mfderiv_id]
  rw [mfderiv_comp x hdiff_e hdiff_symm] at hmf_comp
  let V := fun i : Fin n => mfderiv (𝓡 n) (𝓡 n) e.symm x (EuclideanSpace.single i (1 : ℝ))
  let w := ∑ i, c i • V i
  have orth (b : Fin n) : g.inner (e.symm x) w (V b) = 0 := by
    unfold w
    rw [map_sum, sum_apply]
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact h b
  have zero : w = 0 := by
    by_contra ne
    have bil : g.inner (e.symm x) w w = 0 := by
      change g.inner (e.symm x) w (∑ i, c i • V i) = 0
      rw [map_sum]
      simp only [map_smul, orth, smul_zero, Finset.sum_const_zero]
    exact (g.pos _ w ne).ne' bil
  let B := mfderiv (𝓡 n) (𝓡 n) e (e.symm x)
  have back (i : Fin n) : B (V i) = EuclideanSpace.single i (1 : ℝ) :=
    congrFun (congrArg DFunLike.coe hmf_comp) (EuclideanSpace.single i (1 : ℝ))
  have hz := congrArg B zero
  unfold w at hz
  rw [map_sum, map_zero] at hz
  simp only [map_smul, back] at hz
  change (∑ i, c i • EuclideanSpace.single i (1 : ℝ) : Model n) = 0 at hz
  have ee := congrArg (fun y : Model n => y a) hz
  simpa [Pi.single_apply, mul_ite] using ee

private lemma curvature_skew {n : ℕ} (G : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x : Model n) (a i j k : Fin n) :
    curvature G x a i j k = -curvature G x a j i k := by
  have hsum :
      (∑ b, (christoffel G x a i b * christoffel G x b j k -
        christoffel G x a j b * christoffel G x b i k)) +
      (∑ b, (christoffel G x a j b * christoffel G x b i k -
        christoffel G x a i b * christoffel G x b j k)) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun b _ => by ring)
  unfold curvature
  linarith

/-- Skew in the first curvature pair holds directly in coordinates, even before
any smoothness or nondegeneracy assumption on the matrix field. -/
lemma covariant_skew {n : ℕ} (G : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x : Model n) (a l i j k : Fin n) :
    covariantCurvature G x a l i j k + covariantCurvature G x a l j i k = 0 := by
  have cur : (fun y => curvature G y a i j k) = -(fun y => curvature G y a j i k) :=
    funext (fun y => curvature_skew G y a i j k)
  unfold covariantCurvature coordinateDerivative
  rw [cur, fderiv_neg, neg_apply, add_add_add_comm, neg_add_cancel,
    zero_add, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro b _
  rw [curvature_skew G x b i j k, curvature_skew G x a b j k,
    curvature_skew G x a i b k, curvature_skew G x a i j b]
  ring

theorem main : H1 → H2 → H3 → OMA.R_wp_osserman_conjecture_R1_H2_R1.H1 := by
  intro reconstruct identities szabo M _ _ _ _ _ _ g hflat hder hpoly p x hx a l i j k
  let T := fun l i j k b : Fin 16 =>
    ∑ a, covariantCurvature (chartMetric g p) x a l i j k * chartMetric g p x a b
  have left (l i j k b : Fin 16) : T l i j k b + T l j i k b = 0 := by
    unfold T
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro u _
    rw [← add_mul, covariant_skew, zero_mul]
  have symm (l i j k b : Fin 16) : T l i j k b + T l i k j b + T j i l k b +
      T j i k l b + T k i l j b + T k i j l b = 0 :=
    polarize (fun r s t => T r i s t b) (szabo M g hflat hder hpoly p x hx i b) l j k
  obtain ⟨pair, second⟩ := identities M g p x hx
  exact metric_kernel g p x hx (fun u => covariantCurvature (chartMetric g p) x u l i j k)
    (reconstruct (Fin 16) T left pair second symm l i j k) a

end OMA.R_wp_osserman_conjecture_R1_H2_R1_H1_R1
