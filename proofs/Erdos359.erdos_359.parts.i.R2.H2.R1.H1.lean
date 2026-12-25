import OMAReductions.R_Erdos359_erdos_359_parts_i_R2_H2_R1

-- Credit: @ihor-sokoliuk

/-! A proper interval sum is strictly above its endpoint. In the other
direction, minimality of each greedy step fills the intervening gap. -/

open Finset OMA.R_Erdos359_erdos_359_parts_i_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos359_erdos_359_parts_i_R2_H2_R1.H1 := by
  intro A h m hm
  constructor
  · rintro ⟨i, rfl⟩ ⟨a, b, hab, he⟩
    have hlt : b < i := h.2.1.lt_iff_lt.mp (he.symm ▸ endpoint_lt h hab)
    cases i with
    | zero => omega
    | succ j =>
      exact (h.2.2 j).1.2 a b (fun t ht =>
        mem_Iic.mpr ((mem_Icc.mp ht).2.trans (by omega))) he
  · intro avoid
    suffices aux : ∀ k, m ≤ A k → ∃ i, A i = m from aux m (h.2.1.id_le m)
    intro k
    induction k with
    | zero =>
      intro hle
      exact ⟨0, by have := h.1; omega⟩
    | succ j ih =>
      intro hle
      by_cases hsmall : m ≤ A j
      · exact ih hsmall
      refine ⟨j+1, le_antisymm ((h.2.2 j).2 ?_) hle⟩
      refine ⟨lt_of_not_ge hsmall, ?_⟩
      intro a b hsub he
      rcases lt_trichotomy a b with hab | hab | hab
      · exact avoid ⟨a, b, hab, he⟩
      · subst b
        have haj : a ≤ j := mem_Iic.mp (hsub (mem_Icc.mpr ⟨le_rfl, le_rfl⟩))
        have he' : m = A a := by simpa using he
        exact hsmall (he'.le.trans (h.2.1.monotone haj))
      · rw [Icc_eq_empty_of_lt hab, sum_empty] at he
        omega
