import OMAReductions.R_opg_unit_vector_flows_R2_H2_R1
import Mathlib

/-!
# Simultaneous compactness of the edge coordinates
-/
-- Credit: @ihor-sokoliuk

open Finset Filter
open scoped Topology

theorem OMA.solution : OMA.R_opg_unit_vector_flows_R2_H2_R1.H2 := by
  intro V E _ _ _ src tgt approx
  choose X box length balance using approx
  let K := Set.Icc (fun (_ : E) (_ : Fin 3) => (-1 : ℝ)) (fun _ _ => (1 : ℝ))
  have hK : IsCompact K := isCompact_Icc
  have inside (t : ℕ) : X t ∈ K :=
    ⟨fun e i => (abs_le.mp (box t e i)).1, fun e i => (abs_le.mp (box t e i)).2⟩
  obtain ⟨x, _, s, hs, lim⟩ := hK.tendsto_subseq inside
  have coord (e : E) (i : Fin 3) :
      Tendsto (fun t => X (s t) e i) atTop (𝓝 (x e i)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim e) i
  have eps : Tendsto (fun t => 1 / ((s t : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hs.tendsto_atTop
  let φ : E → EuclideanSpace ℝ (Fin 3) := fun e => WithLp.toLp 2 (x e)
  refine ⟨φ, ?_, ?_⟩
  · intro e
    have hsq : Tendsto (fun t => ∑ i, (X (s t) e i) ^ 2) atTop (𝓝 (∑ i, (x e i) ^ 2)) :=
      tendsto_finsetSum _ fun i _ => (coord e i).pow 2
    have hdiff : |(∑ i, (x e i) ^ 2) - 1| ≤ 0 :=
      le_of_tendsto_of_tendsto' (hsq.sub tendsto_const_nhds).abs eps (fun t => length (s t) e)
    have heq : ‖φ e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hdiff)
    nlinarith [norm_nonneg (φ e)]
  · intro v
    let A := univ.filter (fun e => tgt e = v)
    let B := univ.filter (fun e => src e = v)
    ext i
    have partialSum (S : Finset E) :
        Tendsto (fun t => ∑ e ∈ S, X (s t) e i) atTop (𝓝 (∑ e ∈ S, x e i)) :=
      tendsto_finsetSum _ fun e _ => coord e i
    have rhs := eps.mul_const ((A.card + B.card : ℕ) : ℝ)
    rw [zero_mul] at rhs
    have hdiff : |(∑ e ∈ A, x e i) - ∑ e ∈ B, x e i| ≤ 0 :=
      le_of_tendsto_of_tendsto' ((partialSum A).sub (partialSum B)).abs rhs
        (fun t => balance (s t) v i)
    have hsum (S : Finset E) : (∑ e ∈ S, φ e) i = ∑ e ∈ S, x e i :=
      map_sum (EuclideanSpace.projₗ (𝕜 := ℝ) i) φ S
    exact (hsum A).trans ((sub_eq_zero.mp (abs_nonpos_iff.mp hdiff)).trans (hsum B).symm)

