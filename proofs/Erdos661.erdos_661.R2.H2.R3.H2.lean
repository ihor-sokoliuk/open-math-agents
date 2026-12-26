import OMAReductions.R_Erdos661_erdos_661_R2_H2_R3

/-!
# Pivot tests characterize planar Gram tables

Credit: @ihor-sokoliuk
-/

open EuclideanGeometry

namespace GramPlane

theorem realization : OMA.R_Erdos661_erdos_661_R2_H2_R3.H2 := by
  intro ι G a hA
  let R := fun i j => G a a * G i j - G i a * G j a
  change ((∀ i j, R i j = 0) ∨ (∃ b, 0 < R b b ∧ ∀ i j, R i j * R b b = R i b * R j b)) ↔ _
  constructor
  · rintro (hzero | ⟨b, hb, hcross⟩)
    · refine ⟨fun i => WithLp.toLp 2 ![G i a / Real.sqrt (G a a), 0], ?_⟩
      intro i j
      change G i j = G i a / Real.sqrt (G a a) * (G j a / Real.sqrt (G a a)) + 0 * 0
      rw [div_mul_div_comm, ← sq, Real.sq_sqrt hA.le, zero_mul, add_zero, eq_div_iff hA.ne']
      exact (mul_comm _ _).trans (sub_eq_zero.mp (hzero i j))
    · refine ⟨fun i => WithLp.toLp 2
        ![G i a / Real.sqrt (G a a), R i b / Real.sqrt (G a a * R b b)], ?_⟩
      intro i j
      change G i j = G i a / Real.sqrt (G a a) * (G j a / Real.sqrt (G a a)) +
        R i b / Real.sqrt (G a a * R b b) * (R j b / Real.sqrt (G a a * R b b))
      rw [div_mul_div_comm, ← sq, Real.sq_sqrt hA.le, div_mul_div_comm, ← sq,
        Real.sq_sqrt (mul_pos hA hb).le, ← hcross]
      field_simp
      dsimp [R]
      ring
  · rintro ⟨x, hx⟩
    let t := fun i => x a 0 * x i 1 - x a 1 * x i 0
    have hR : ∀ i j, R i j = t i * t j := by
      intro i j
      simp only [R, t, hx]
      ring
    by_cases hb : ∃ b, t b ≠ 0
    · obtain ⟨b, hb⟩ := hb
      refine Or.inr ⟨b, ?_, ?_⟩
      · rw [hR, ← sq]
        exact sq_pos_of_ne_zero hb
      · intro i j
        simp only [hR]
        ring
    · push Not at hb
      exact Or.inl (fun i j => by rw [hR, hb i, zero_mul])

theorem exact_iff : OMA.R_Erdos661_erdos_661_R2.H2 ↔ OMA.R_Erdos661_erdos_661_R2_H2_R3.H1 :=
  ⟨OMA.R_Erdos661_erdos_661_R2_H2_R3.tables_of_dyadic,
    fun h => OMA.R_Erdos661_erdos_661_R2_H2_R3.of_tables h realization⟩

end GramPlane

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R2_H2_R3.H2 :=
  GramPlane.realization

