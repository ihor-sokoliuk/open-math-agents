import OMAReductions.R_arxiv_1911_02672_R2_H2_R1

/-!
# Counting unique representatives

Every listed color contributes at least two after adding one unit
to each fiber of size one. Colors outside the list can be ignored.
-/
-- Credit: @ihor-sokoliuk

open Finset

theorem OMA.solution : OMA.R_arxiv_1911_02672_R2_H2_R1.H2 := by
  classical
  intro V A C c cover
  let fiber (a : ℕ) := A.filter (fun u => c u = a)
  let B := C.filter (fun a => (fiber a).card = 1)
  let U := A.filter (fun u => c u ∈ B)
  have total : 2*C.card ≤ A.card + B.card := by
    have pos (a : ℕ) (ha : a ∈ C) : 0 < (fiber a).card := by
      obtain ⟨u,hu,eq⟩ := mem_image.mp (cover ha)
      exact card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,eq⟩⟩
    calc
      _ = ∑ _a ∈ C, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ C, ((fiber a).card + if (fiber a).card = 1 then 1 else 0) := by
        refine sum_le_sum fun a ha => ?_
        have := pos a ha
        split <;> omega
      _ = (A.filter (fun u => c u ∈ C)).card + B.card := by
        rw [sum_add_distrib]
        dsimp only [fiber, B]
        rw [sum_card_fiberwise_eq_card_filter, ← sum_filter]
        simp
      _ ≤ _ := Nat.add_le_add_right (card_le_card (filter_subset _ _)) _
  have ge : B.card ≤ U.card := by
    apply card_le_card_of_surjOn c
    intro a ha
    obtain ⟨u,hu,eq⟩ := mem_image.mp (cover (mem_filter.mp ha).1)
    exact ⟨u,mem_filter.mpr ⟨hu,eq.symm ▸ ha⟩,eq⟩
  refine ⟨U,filter_subset _ _,by omega,?_⟩
  intro u hu
  obtain ⟨ua,ub⟩ := mem_filter.mp hu
  obtain ⟨uc,one⟩ := mem_filter.mp ub
  refine ⟨uc,?_⟩
  intro z hz eq
  have h1 : u ∈ fiber (c u) := mem_filter.mpr ⟨ua,rfl⟩
  have h2 : z ∈ fiber (c u) := mem_filter.mpr ⟨hz,eq⟩
  exact card_le_one.mp one.le _ h2 _ h1

