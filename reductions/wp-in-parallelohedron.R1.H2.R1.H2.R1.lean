import OMAReductions.R_wp_in_parallelohedron_R1_H2_R1

/-! # A finite system of vertex inequalities for a covering lattice

The parent reductions, including @dzako’s PR 268478, supply the normalized high-dimensional, non-product
branch and the original definition of a parallelohedron. The new certificate
uses only generating points and lattice vectors no longer than twice their radius.
-/
namespace OMA.R_wp_in_parallelohedron_R1_H2_R1_H2_R1
open OMA.S_wp_in_parallelohedron

/-- Find an affine image and a covering lattice for which every generating
point satisfies the indicated one-sided inequalities for lattice vectors that cannot split into two nonzero lattice vectors with nonnegative inner product. -/
def H1 : Prop :=
  ∀ (d : ℕ), 6 ≤ d →
    (∀ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      (0 : EuclideanSpace ℝ (Fin d)) ∈ voronoiCell b ∧
      Convex ℝ (voronoiCell b) ∧
      ∀ x ∈ voronoiCell b, -x ∈ voronoiCell b) →
    ∀ P : Set (EuclideanSpace ℝ (Fin d)),
      IsParallelohedron P →
      (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P →
      ¬ (∃ (k : ℕ) (hk : 1 ≤ k ∧ k < d)
        (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b₁ : Module.Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)))
        (b₂ : Module.Basis (Fin (d - k)) ℝ (EuclideanSpace ℝ (Fin (d - k)))),
        P = T '' {x : EuclideanSpace ℝ (Fin d) |
          WithLp.toLp 2 (fun i : Fin k => x ⟨i.1, by omega⟩) ∈ voronoiCell b₁ ∧
          WithLp.toLp 2 (fun j : Fin (d - k) => x ⟨k + j.1, by omega⟩) ∈ voronoiCell b₂}) →
      ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
        (V : Finset (EuclideanSpace ℝ (Fin d))) (R : ℝ),
        A '' P = convexHull ℝ (V : Set _) ∧
        (∀ x ∈ V, ‖x‖ ≤ R) ∧
        (∀ x, ∃ v ∈ lattice b, x-v ∈ A '' P) ∧
        (∀ x ∈ V, ∀ v ∈ lattice b, v ≠ 0 → ‖v‖ ≤ 2*R →
       (∀ u ∈ lattice b, ∀ w ∈ lattice b, u ≠ 0 → w ≠ 0 →
        v=u+w → inner ℝ u w < 0) →
          2*inner ℝ x v ≤ ‖v‖^2)

/-- For any finite hull covered by lattice translates, the short-vector test
is finite and equivalent to equality with the closed Voronoi cell. -/
def H2 : Prop :=
  (∀ (d : ℕ) (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
    ∃ W : Finset (EuclideanSpace ℝ (Fin d)), W.card ≤ 2*(2^d-1) ∧
      ∀ v ∈ lattice b, v ≠ 0 →
       (∀ u ∈ lattice b, ∀ w ∈ lattice b, u ≠ 0 → w ≠ 0 →
        v=u+w → inner ℝ u w < 0) → v ∈ W) ∧
  ∀ (d : ℕ) (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (V : Finset (EuclideanSpace ℝ (Fin d))) (R : ℝ),
    (∀ x ∈ V, ‖x‖ ≤ R) →
    (∀ x, ∃ v ∈ lattice b, x-v ∈ convexHull ℝ (V : Set _)) →
    ({v ∈ lattice b | v ≠ 0 ∧ ‖v‖ ≤ 2*R}).Finite ∧
    (convexHull ℝ (V : Set _) = voronoiCell b ↔
     ∀ x ∈ V, ∀ v ∈ lattice b, v ≠ 0 → ‖v‖ ≤ 2*R →
       (∀ u ∈ lattice b, ∀ w ∈ lattice b, u ≠ 0 → w ≠ 0 →
        v=u+w → inner ℝ u w < 0) →
       2*inner ℝ x v ≤ ‖v‖^2)

theorem main : H1 → H2 → OMA.R_wp_in_parallelohedron_R1_H2_R1.H2 := by
  intro certificate finiteTest d hd props P poly zero nonproduct
  obtain ⟨A,b,V,R,hull,bound,cover,tests⟩ := certificate d hd props P poly zero nonproduct
  rw [hull] at cover
  exact ⟨A,b,hull.trans ((finiteTest.2 d b V R bound cover).2.mpr tests)⟩

end OMA.R_wp_in_parallelohedron_R1_H2_R1_H2_R1
