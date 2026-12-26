import OMAReductions.R_oeis_a237615_R1_H1_R1

-- Credit: @ihor-sokoliuk
/-!
# Optimality of the maximal next-interval rule

Every cover must contain an interval meeting e+1. That interval
cannot meet a point beyond the greedy step, so removing it leaves
a cover of the suffix by one fewer interval.
-/

open Finset

theorem OMA.solution : OMA.R_oeis_a237615_R1_H1_R1.H1 := by
  classical
  intro α C f convex inc step j
  have grows (m e : ℕ) : e ≤ f^[m] e := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (inc _)
  induction j with
  | zero =>
    intro e y
    change y ≤ e ↔ _
    constructor
    · intro h
      exact ⟨∅, le_rfl, fun n h₁ h₂ => by omega⟩
    · rintro ⟨S,hS,cover⟩
      by_contra! h
      obtain ⟨i,hi,_⟩ := cover y h le_rfl
      have := card_pos.mpr ⟨i,hi⟩
      omega
  | succ j ih =>
    intro e y
    rw [Function.iterate_succ_apply]
    have he := inc e
    constructor
    · intro h
      obtain ⟨S,hS,cover⟩ := (ih _ _).mp h
      by_cases ht : e < f e
      · obtain ⟨i,hl,hr⟩ := (step e (f e) ht).mp le_rfl
        refine ⟨insert i S, (card_insert_le _ _).trans (Nat.succ_le_succ hS), ?_⟩
        intro n hn hy
        by_cases hle : n ≤ f e
        · exact ⟨i, mem_insert_self _ _, convex i _ _ _ hn hle hl hr⟩
        obtain ⟨a,ha,hc⟩ := cover n (by omega) hy
        exact ⟨a,mem_insert_of_mem ha,hc⟩
      · exact ⟨S,by omega,fun n hn hy => cover n (by omega) hy⟩
    · rintro ⟨S,hS,cover⟩
      by_cases h : y ≤ e
      · exact h.trans (he.trans (grows j (f e)))
      obtain ⟨i,hi,hc⟩ := cover (e+1) (by omega) (by omega)
      apply (ih _ _).mpr
      refine ⟨S.erase i, ?_, ?_⟩
      · rw [card_erase_of_mem hi]
        omega
      intro n hn hy
      obtain ⟨a,ha,ha'⟩ := cover n (by omega) hy
      refine ⟨a,mem_erase.mpr ⟨?_,ha⟩,ha'⟩
      intro eq
      subst a
      exact hn.not_ge ((step e n (by omega)).mpr ⟨i,hc,ha'⟩)
