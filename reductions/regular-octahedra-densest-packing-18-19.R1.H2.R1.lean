import OMAReductions.R_regular_octahedra_densest_packing_18_19_R1

/-! # Count the centers in a Euclidean ball

Use @nlhoahiep's model and the parent reduction's nontranslation branch.
Count each isometry by the image of the reference center, retaining its
orientation in the packing constraints. The analytic comparison is valid
for arbitrary packings and arbitrary real radii. -/
namespace OMA.R_regular_octahedra_densest_packing_18_19_R1_H2_R1

open OMA.S_regular_octahedra_densest_packing_18_19 MeasureTheory Filter
open scoped ENNReal

/-- A discrete center-density bound for the specified branch of packings. -/
def H1 : Prop := ∀ F : Set (E3 ≃ᵢ E3), IsPacking F →
    (∃ f ∈ F, ∀ v : E3, ∃ p : E3, f p ≠ p+v) →
    let N := fun (r : ℝ) => ({f : E3 ≃ᵢ E3 | f ∈ F ∧ f 0 ∈ Metric.ball 0 r} : Set _).ncard
    limsup (fun r : ℝ => (N r : ℝ≥0∞)*volume octahedron / volume (Metric.ball (0 : E3) r))
      atTop ≤ ENNReal.ofReal (18/19)

/-- Local finiteness, center separation, boundary nullity, radius-one bounds
and exact equality of the two real-radius upper densities. -/
def H2 : Prop := ∀ F : Set (E3 ≃ᵢ E3), IsPacking F →
  let A := fun (r : ℝ) => {f : E3 ≃ᵢ E3 | f ∈ F ∧ f 0 ∈ Metric.ball 0 r}
  let U := ⋃ f ∈ F, f '' octahedron
  let C := fun r => ((A r).ncard : ℝ≥0∞)*volume octahedron
  (∀ f ∈ F, ∀ g ∈ F, f ≠ g → (1:ℝ)/3 ≤ dist (f 0) (g 0)) ∧
  (∀ r : ℝ, (A r).Finite) ∧ volume (frontier octahedron) = 0 ∧
  (∀ r : ℝ, C r ≤ volume (Metric.ball (0 : E3) (r+1) ∩ U) ∧
    volume (Metric.ball (0 : E3) r ∩ U) ≤ C (r+1)) ∧
  density U = limsup (fun r : ℝ => C r / volume (Metric.ball (0 : E3) r)) atTop

theorem main : H1 → H2 → OMA.R_regular_octahedra_densest_packing_18_19_R1.H2 := by
  intro h geom F pack nontr
  rw [(geom F pack).2.2.2.2]
  exact h F pack nontr

end OMA.R_regular_octahedra_densest_packing_18_19_R1_H2_R1
