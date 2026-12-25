import OMAReductions.R_CernyConjecture_cerny_conjecture_R3_H1_R1_H2_R1

-- Credit: @ihor-sokoliuk
/-!
# Antichain compression of winning regions

Winning regions are downwards closed because the requested index does not
have to be contained in the current set. Store only maximal winners.
-/

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R3_H1_R1_H2_R1.H1 := by
  intro Q I _ _ move k step
  classical
  let W := fun j : ℕ => step^[j] (fun S => S.card ≤ 1)
  have rule (j : ℕ) (S : Finset Q) :
      W (j+1) S ↔ S.card ≤ 1 ∨ ∃ i, ∀ f, move i f → W j (S.image f) := by
    unfold W
    rw [Function.iterate_succ_apply']
  have downward (j : ℕ) (S T : Finset Q) (sub : S ⊆ T) (ht : W j T) : W j S := by
    induction j generalizing S T with
    | zero => exact (Finset.card_le_card sub).trans ht
    | succ j ih =>
      apply (rule j S).mpr
      rcases (rule j T).mp ht with small | ⟨i, hi⟩
      · exact Or.inl ((Finset.card_le_card sub).trans small)
      exact Or.inr ⟨i, fun f hf => ih _ _ (Finset.image_mono f sub) (hi f hf)⟩
  change W k Finset.univ ↔ _
  constructor
  · intro win
    let A := fun j => Finset.univ.filter fun S : Finset Q =>
      W j S ∧ ∀ T, W j T → S ⊆ T → S = T
    have cover (j : ℕ) (S : Finset Q) (hs : W j S) : ∃ T ∈ A j, S ⊆ T := by
      let B := Finset.univ.filter fun T : Finset Q => W j T ∧ S ⊆ T
      obtain ⟨T, ht, maximal⟩ := Finset.exists_max_image B Finset.card
        ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, Finset.Subset.refl S⟩⟩
      obtain ⟨htw, sub⟩ := (Finset.mem_filter.mp ht).2
      refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htw, ?_⟩, sub⟩
      intro U hu tu
      exact Finset.eq_of_subset_of_card_le tu (maximal U (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hu, sub.trans tu⟩))
    refine ⟨A, ?_, ?_, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, win,
        fun T _ sub => Finset.Subset.antisymm sub (Finset.subset_univ T)⟩
    · intro j _ S hs T ht sub
      exact (Finset.mem_filter.mp hs).2.2 T (Finset.mem_filter.mp ht).2.1 sub
    · intro S hs
      exact (Finset.mem_filter.mp hs).2.1
    · intro j _ S hs
      rcases (rule j S).mp (Finset.mem_filter.mp hs).2.1 with small | ⟨i, hi⟩
      · exact Or.inl small
      exact Or.inr ⟨i, fun f hf => cover j _ (hi f hf)⟩
  · rintro ⟨A, top, _, base, next⟩
    have sound (j : ℕ) (hj : j ≤ k) (S : Finset Q) (hs : S ∈ A j) : W j S := by
      induction j generalizing S with
      | zero => exact base S hs
      | succ j ih =>
        apply (rule j S).mpr
        rcases next j hj S hs with small | ⟨i, hi⟩
        · exact Or.inl small
        refine Or.inr ⟨i, ?_⟩
        intro f hf
        obtain ⟨T, ht, sub⟩ := hi f hf
        exact downward j _ T sub (ih (by omega) T ht)
    exact sound k le_rfl _ top
