import OMAReductions.R_mo_99300_R1_H2_R2

-- Step mo-99300.R1.H2.R2.H1
-- Credit: @ihor-sokoliuk

/-!
Carry the integral numerator and denominator together through the continuant
recurrence. Like mathlib's GenContFract.exists_gcf_pair_rat_eq_of_nth_contsAux
in Computation/TerminatesIffRat.lean, the argument accounts for the constant
tail after termination, here retaining integer witnesses.
-/

open GenContFract
open GenContFract (of)

theorem OMA.solution : OMA.R_mo_99300_R1_H2_R2.H1 := by
  intro x n
  have integral (k : ℕ) : ∃ a b : ℤ, ((of x).contsAux k).a = (a : ℝ) ∧
      ((of x).contsAux k).b = (b : ℝ) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | k
      · exact ⟨1, 0, by simp [contsAux]⟩
      · exact ⟨⌊x⌋, 1, by simp⟩
      obtain ⟨a, b, ha, hb⟩ := ih (k+1) (by omega)
      cases hs : (of x).s.get? k with
      | none =>
        rw [contsAux_stable_step_of_terminated hs]
        exact ⟨a, b, ha, hb⟩
      | some gp =>
        obtain ⟨c, d, hc, hd⟩ := ih k (by omega)
        obtain ⟨one, z, hz⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
        refine ⟨z*a+c, z*b+d, ?_⟩
        rw [contsAux_recurrence hs rfl rfl]
        change gp.b * ((of x).contsAux (k+1)).a + gp.a * ((of x).contsAux k).a = _ ∧
          gp.b * ((of x).contsAux (k+1)).b + gp.a * ((of x).contsAux k).b = _
        simp only [one, hz, ha, hb, hc, hd, one_mul, Int.cast_add, Int.cast_mul, and_self]
  exact integral (n+1)
