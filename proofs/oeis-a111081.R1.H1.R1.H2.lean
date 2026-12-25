import OMAReductions.R_oeis_a111081_R1_H1_R1

/-!
# A geometric array with finite columns

Credit: @ihor-sokoliuk
-/

open Finset OMA.R_oeis_a111081_R1_H1_R1

namespace DyadicPassage

lemma column (m j : ℕ) :
    (∑' d : ℕ, if d < m then (1/4:ℝ)^j else 0) = (m : ℝ) / (4:ℝ)^j := by
  rw [tsum_eq_sum (s := range m) (fun d hd => if_neg (by simpa using hd))]
  rw [sum_congr (s₂ := range m) rfl
    (fun d hd => if_pos (mem_range.mp hd) : ∀ d ∈ range m,
      (if d < m then (1/4:ℝ)^j else 0) = (1/4:ℝ)^j)]
  simp [div_eq_mul_inv]

lemma swap (T : ℕ → ℕ) :
    Summable (fun d : ℕ => ∑' j : ℕ, if d < T j then (1/4:ℝ)^j else 0) ↔
      Summable (fun j : ℕ => (T j : ℝ) / (4:ℝ)^j) := by
  let f := fun x : ℕ × ℕ => if x.1 < T x.2 then (1/4:ℝ)^x.2 else 0
  have hf : 0 ≤ f := by
    intro x
    change (0:ℝ) ≤ if x.1 < T x.2 then (1/4:ℝ)^x.2 else 0
    split <;> positivity
  have row (d : ℕ) : Summable (fun j => f (d,j)) :=
    layer_summable (fun j => d < T j)
  have col (j : ℕ) : Summable (fun d => f (d,j)) := by
    refine summable_of_ne_finset_zero (s := range (T j)) fun d hd => ?_
    exact if_neg (by simpa using hd)
  have h1 := summable_prod_of_nonneg hf
  have h2 := summable_prod_of_nonneg (f := fun x : ℕ × ℕ => f x.swap)
    (fun x => hf x.swap)
  rw [and_iff_right row] at h1
  simp only [Prod.swap_prod_mk,and_iff_right col] at h2
  have h3 : Summable f ↔ Summable (fun x : ℕ × ℕ => f x.swap) :=
    ⟨fun h => h.prod_symm,fun h => h.prod_symm⟩
  have h := (h1.symm.trans h3).trans h2
  simpa only [f,column] using h

end DyadicPassage

theorem OMA.solution : OMA.R_oeis_a111081_R1_H1_R1.H2 := DyadicPassage.swap

