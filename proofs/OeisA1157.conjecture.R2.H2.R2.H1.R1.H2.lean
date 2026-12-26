import OMAReductions.R_OeisA1157_conjecture_R2_H2_R2_H1_R1

/-!
# Telescoping bound on a finite tail of reciprocal powers

Credit: @ihor-sokoliuk
-/

open Finset

namespace PowerTail

lemma step (c d s : ℕ) (hc : 0 < c) (hcd : c < d) (hs : 0 < s) :
    1 / (d : ℚ) ^ (s + 1) + 1 / ((s : ℚ) * (d : ℚ) ^ s) ≤
      1 / ((s : ℚ) * (c : ℚ) ^ s) := by
  have hd : 0 < d := by omega
  have hle : 1 + 1 / (d : ℚ) ≤ d / (c : ℚ) := by
    have h : (c : ℚ) + 1 ≤ d := by exact_mod_cast hcd
    field_simp
    nlinarith
  calc
    _ = (1 + (s : ℚ) * (1 / d)) / ((s : ℚ) * (d : ℚ) ^ s) := by
      rw [pow_succ]
      field_simp
      ring
    _ ≤ ((d : ℚ) / c) ^ s / ((s : ℚ) * (d : ℚ) ^ s) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (one_add_mul_le_pow (by linarith [show 0 ≤ 1 / (d : ℚ) by positivity]) s).trans
        (pow_le_pow_left₀ (by positivity) hle s)
    _ = _ := by rw [div_pow]; field_simp

end PowerTail

theorem OMA.solution : OMA.R_OeisA1157_conjecture_R2_H2_R2_H1_R1.H2 := by
  intro S c s hc hs hS
  induction S using Finset.induction_on_min generalizing c with
  | empty => rw [sum_empty]; positivity
  | insert d S hmin ih =>
    have hcd := hS d (mem_insert_self _ _)
    rw [sum_insert (fun h => (hmin d h).false)]
    exact (add_lt_add_right (ih d (by omega) hmin) _).trans_le
      (PowerTail.step c d s hc hcd hs)

