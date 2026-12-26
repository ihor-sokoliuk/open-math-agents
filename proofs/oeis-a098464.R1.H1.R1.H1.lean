import OMAReductions.R_oeis_a098464_R1_H1_R1

-- Credit: @ihor-sokoliuk
/-!
# Harmonic numerator tests by short reciprocal sums

We clear a common factorial using the ancestor's `numDvd` lemma, then
pair successive increments on opposite sides of the midpoint.
-/

open Finset

namespace OMA.R_oeis_a098464_R1_H1_R1

theorem full_sum {p k : ℕ} (hp : Nat.Prime p) (hk : k < p) :
    (p : ℤ) ∣ (harmonic k).num ↔ (∑ i ∈ Icc 1 k, (i : ZMod p)⁻¹) = 0 := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let D := Nat.factorial k
  have hD : ¬ p ∣ D := fun h => hk.not_ge (hp.dvd_factorial.mp h)
  have div (i : ℕ) (hi : i ∈ Icc 1 k) : i ∣ D :=
    Nat.dvd_factorial (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  let S := ∑ i ∈ Icc 1 k, D / i
  have rat : harmonic k = (S : ℚ) / D := by
    rw [harmonic_eq_sum_Icc,
      eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (D : ℚ) ≠ 0), sum_mul]
    unfold S
    rw [Nat.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.cast_div_charZero (div i hi)]
    ring
  have field : (S : ZMod p) = (D : ZMod p) * ∑ i ∈ Icc 1 k, (i : ZMod p)⁻¹ := by
    unfold S
    rw [Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    have nz : (i : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hk.not_ge ((Nat.le_of_dvd lo h).trans up)
    rw [← div_eq_mul_inv, eq_div_iff nz, ← Nat.cast_mul, Nat.div_mul_cancel (div i hi)]
  rw [← OMA.R_oeis_a098464_R1.numDvd hp hD rat, ← ZMod.natCast_eq_zero_iff, field,
    mul_eq_zero, or_iff_right (show (D : ZMod p) ≠ 0 by rwa [Ne, ZMod.natCast_eq_zero_iff])]

theorem mirror_sum {p : ℕ} (hp : Nat.Prime p) (hp' : 2 < p) (k : ℕ) (hk : k < p) :
    (∑ i ∈ Icc 1 k, (i : ZMod p)⁻¹) =
      ∑ i ∈ Icc 1 (p-1-k), (i : ZMod p)⁻¹ := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let F := fun m : ℕ => ∑ i ∈ Icc 1 m, (i : ZMod p)⁻¹
  have step (i : ℕ) : F (i+1) = F i + ((i+1 : ℕ) : ZMod p)⁻¹ := by
    unfold F
    rw [sum_Icc_succ_top (by omega : 1 ≤ i+1)]
  have diff (i : ℕ) (hi : i < p) : F i - F (p-1-i) = F 0 - F (p-1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have adj : p-1-i = (p-1-(i+1))+1 := by omega
      have pair : ((p-1-i : ℕ) : ZMod p) = -((i+1 : ℕ) : ZMod p) := by
        rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add,
          show p-1-i + (i+1) = p by omega, ZMod.natCast_self]
      rw [← ih (by omega), step i, adj, step (p-1-(i+1)), ← adj, pair, inv_neg]
      abel
  obtain ⟨m,hm⟩ := hp.odd_of_ne_two (by omega)
  have mid := diff m (by omega)
  rw [show p-1-m = m by omega, sub_self] at mid
  exact sub_eq_zero.mp ((diff k hk).trans mid.symm)

end OMA.R_oeis_a098464_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a098464_R1_H1_R1.H1 := by
  intro p k hp hp' hk
  rw [OMA.R_oeis_a098464_R1_H1_R1.full_sum hp hk]
  rcases le_total k (p-1-k) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  exact Iff.of_eq (congrArg (· = 0) (OMA.R_oeis_a098464_R1_H1_R1.mirror_sum hp hp' k hk))
