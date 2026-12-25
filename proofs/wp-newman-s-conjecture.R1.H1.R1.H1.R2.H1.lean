import OMAReductions.R_wp_newman_s_conjecture_R1_H1_R1_H1_R2

-- Step wp-newman-s-conjecture.R1.H1.R1.H1.R2.H1
-- Credit: @ihor-sokoliuk

/-! Subtract the last coefficient times the full geometric sum.
The remaining powers are linearly independent over the rationals
because the prime cyclotomic polynomial has degree p−1. -/

open Finset

lemma OMA.prime_powers_independent {p : ℕ} (hp : p.Prime) {ζ : ℂ}
    (hz : IsPrimitiveRoot ζ p) :
    LinearIndependent ℚ (fun i : Fin (p-1) => ζ^i.val) := by
  have deg : (minpoly ℚ ζ).natDegree = p-1 := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hz hp.pos,
      Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  rw [← deg]
  exact linearIndependent_pow ζ

theorem OMA.solution : OMA.R_wp_newman_s_conjecture_R1_H1_R1_H1_R2.H1 := by
  intro p hp ζ hz a z r hr
  let b := fun i => a i - a (p-1)
  have sum_zero : (∑ i ∈ range p, (b i : ℂ) * ζ^i) = 0 := by
    simp only [b, Rat.cast_sub, sub_mul, sum_sub_distrib]
    rw [z, ← mul_sum, hz.geom_sum_eq_zero hp.one_lt, mul_zero, sub_zero]
  have reduced : (∑ i ∈ range (p-1), (b i : ℂ) * ζ^i) = 0 := by
    have split := sum_range_succ (fun i => (b i : ℂ) * ζ^i) (p-1)
    rw [Nat.sub_add_cancel hp.pos, sum_zero, show b (p-1) = 0 from sub_self _,
      Rat.cast_zero, zero_mul, add_zero] at split
    exact split.symm
  have vanish : (∑ i : Fin (p-1), b i.val • ζ^i.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => b i • ζ^i)]
    simpa only [Rat.smul_def] using reduced
  by_cases h : r < p-1
  · exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp
      (OMA.prime_powers_independent hp hz)) (fun i => b i.val) vanish ⟨r, h⟩)
  · rw [show r = p-1 by omega]
