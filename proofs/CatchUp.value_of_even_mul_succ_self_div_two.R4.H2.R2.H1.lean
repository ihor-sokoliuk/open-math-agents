import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R4_H2_R2

-- Credit: @ihor-sokoliuk

/-! # Compress one Catch-Up turn to a canonical subset

We use the shift and one-pick lemmas of the existing reduction
CatchUp.value_of_even_mul_succ_self_div_two.R4, lines 71–154. -/

open CatchUp OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4

namespace OMA.CatchUpTurn

/-- A nonloss at positive deficit starts with a nonlosing choice. If
the chosen counter exactly covers the deficit, the turn passes. -/
lemma good_pick {S : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (h : valueAux S 0 d false ≠ .loss) :
    ∃ x ∈ S, (x < d ∧ valueAux (S.erase x) 0 (d-x) false ≠ .loss) ∨
      (d ≤ x ∧ valueAux (S.erase x) 0 (x-d) false ≠ .win) := by
  have hne : S ≠ ∅ := by
    intro he
    subst S
    rw [valueAux] at h
    simp [hd] at h
  rw [valueAux] at h
  simp only [hne, ↓reduceIte] at h
  by_cases hsum : 0 + S.sum (fun i => i) < d
  · exact (h (if_pos hsum)).elim
  simp only [hsum, ↓reduceIte, Ne, best_eq_loss_iff] at h
  push Not at h
  obtain ⟨o, ho, hout⟩ := h
  obtain ⟨⟨x, hx⟩, _, rfl⟩ := List.mem_map.mp ho
  refine ⟨x, hx, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hout
  by_cases hx' : d ≤ x
  · rw [if_pos hx', valueAux_shift_sub _ d x hx' false] at hout
    exact Or.inr ⟨hx', fun hw => hout (neg_eq_loss_iff.mpr hw)⟩
  · rw [if_neg hx', valueAux_shift_sub _ x d (by omega) false] at hout
    exact Or.inl ⟨by omega, hout⟩

lemma remove_first (S T : Finset ℕ) (x : ℕ) :
    S \ insert x T = S.erase x \ T := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
  tauto

/-- Forget the order but retain the fact that one counter of the
chosen set can be put last to cross the deficit. -/
lemma crossing_set (S : Finset ℕ) : ∀ d : ℕ, 0 < d → valueAux S 0 d false ≠ .loss →
    ∃ U : Finset ℕ, U ⊆ S ∧ (∃ y ∈ U, U.sum id < d + y) ∧ d ≤ U.sum id ∧
      valueAux (S \ U) 0 (U.sum id - d) false ≠ .win := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro d hd hn
    obtain ⟨x, hx, hmove⟩ := good_pick hd hn
    rcases hmove with ⟨hlt, hnext⟩ | ⟨hge, hnext⟩
    · obtain ⟨U, hU, ⟨y, hy, hyl⟩, hle, hv⟩ :=
        ih (S.erase x) (Finset.erase_ssubset hx) (d-x) (by omega) hnext
      have hxU : x ∉ U := fun h => Finset.notMem_erase x S (hU h)
      have hi : insert x U ⊆ S :=
        Finset.insert_subset hx (hU.trans (Finset.erase_subset _ _))
      refine ⟨insert x U, hi, ?_⟩
      have hu : (insert x U).sum id = x + U.sum id := Finset.sum_insert hxU
      rw [hu, remove_first, show x + U.sum id - d =
        U.sum id - (d-x) by omega]
      exact ⟨⟨y, Finset.mem_insert_of_mem hy, by omega⟩, by omega, hv⟩
    · refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, ?_⟩
      have he : S \ {x} = S.erase x := by ext y; simp; tauto
      rw [Finset.sum_singleton, id_eq, he]
      exact ⟨⟨x, Finset.mem_singleton_self x, by omega⟩, hge, hnext⟩

/-- With a losing starting position, playing any preliminary subset
that stays below the deficit leaves a losing position. -/
lemma loss_prefix (T : Finset ℕ) : ∀ {S : Finset ℕ} {d : ℕ}, T ⊆ S → T.sum id < d →
    valueAux S 0 d false = .loss →
    valueAux (S \ T) 0 (d - T.sum id) false = .loss := by
  induction T using Finset.induction_on with
  | empty =>
    intro S d _ _ h
    simpa using h
  | @insert x T hx ih =>
    intro S d hsub hlt h
    have hxS := hsub (Finset.mem_insert_self x T)
    have hT : T ⊆ S.erase x := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hx hy,
        hsub (Finset.mem_insert_of_mem hy)⟩
    have hu : (insert x T).sum id = x + T.sum id := Finset.sum_insert hx
    rw [hu] at hlt
    rw [hu, remove_first,
      show d - (x + T.sum id) = d-x-T.sum id by omega]
    exact ih hT (by omega) (loss_underpick h hxS (by omega))

end OMA.CatchUpTurn

open OMA.CatchUpTurn

theorem OMA.solution : OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4_H2_R2.H1 := by
  intro S d hd
  constructor
  · intro h
    obtain ⟨U, hU, ⟨y, hy, hyl⟩, hle, hv⟩ := crossing_set S d hd h
    let x := U.max' ⟨y, hy⟩
    have hx : x ∈ U := Finset.max'_mem _ _
    have hyx : y ≤ x := Finset.le_max' _ _ hy
    have hs : (U.erase x).sum id + x = U.sum id := Finset.sum_erase_add _ _ hx
    refine ⟨U.erase x, (Finset.erase_subset x U).trans hU, by omega,
      x, Finset.mem_sdiff.mpr ⟨hU hx, Finset.notMem_erase _ _⟩, ?_, by omega, ?_⟩
    · intro z hz
      obtain ⟨hzx, hzU⟩ := Finset.mem_erase.mp hz
      exact lt_of_le_of_ne (Finset.le_max' _ _ hzU) hzx
    · rw [Finset.insert_erase hx, hs]
      exact hv
  · rintro ⟨T, hT, ht, x, hx, _, hge, hv⟩ h
    have hl := loss_prefix T hT ht h
    have hw := loss_catch_pick hl hx (by omega)
    have he : S \ insert x T = (S \ T).erase x := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    rw [he, show T.sum id + x - d = x - (d - T.sum id) by omega] at hv
    exact hv hw
