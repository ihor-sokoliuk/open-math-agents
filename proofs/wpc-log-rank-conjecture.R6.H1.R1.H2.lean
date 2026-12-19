import OMAReductions.R_wpc_log_rank_conjecture_R6_H1_R1

/-!
# Rank-sized row tests, including the all-true column

Select a basis for the restricted rows of the complement matrix. Comparing
columns and testing a column against zero are both linear conditions.
-/

open OMA.S_wpc_log_rank_conjecture Finset

theorem OMA.solution : OMA.R_wpc_log_rank_conjecture_R6_H1_R1.H2 := by
  classical
  intro X Y _ _ _ _ f S
  let M := commMatrix (fun x y => !f x y)
  let V := M.row '' (↑S : Set X)
  obtain ⟨T, ht, hcard, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ V
  obtain ⟨I, hi, hinj, himg⟩ := exists_subset_injOn_image_eq_of_surjOn
    (f:=M.row) (↑S : Set X) T ht
  have hle : I.card ≤ (commMatrix f).rank + 1 := by
    rw [← card_image_of_injOn hinj, himg, hcard]
    refine le_trans ?_ (OMA.R_wpc_log_rank_conjecture_R6.rank_not_le f)
    change _ ≤ M.rank
    rw [Matrix.rank_eq_finrank_span_row]
    exact Submodule.finrank_mono (Submodule.span_mono (Set.image_subset_range _ _))
  have test (P : (Y → ℝ) → Prop) (hzero : P 0)
      (hadd : ∀ u v, P u → P v → P (u+v)) (hsmul : ∀ (c : ℝ) u, P u → P (c • u))
      (hs : ∀ x ∈ I, P (M.row x)) : ∀ x ∈ S, P (M.row x) := by
    intro x hx
    have hm : M.row x ∈ Submodule.span ℝ (↑T : Set (Y → ℝ)) := by
      rw [hspan]
      exact Submodule.subset_span (show M.row x ∈ V from ⟨x, hx, rfl⟩)
    refine Submodule.span_induction (p:=fun u _ => P u) ?_ hzero
      (fun u v _ _ => hadd u v) (fun c u _ => hsmul c u) hm
    intro u hu
    change u ∈ T at hu
    rw [← himg] at hu
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    exact hs a ha
  have hzero (x : X) (y : Y) : M.row x y = 0 ↔ f x y = true := by
    change (if !f x y then (1 : ℝ) else 0) = 0 ↔ _
    cases f x y <;> simp
  have heq (x : X) (y z : Y) : M.row x y = M.row x z ↔ f x y = f x z := by
    change (if !f x y then (1 : ℝ) else 0) = (if !f x z then 1 else 0) ↔ _
    cases f x y <;> cases f x z <;> simp
  refine ⟨I, fun _ hx => hi hx, hle, ?_, ?_⟩
  · intro y z h x hx
    apply (heq x y z).mp
    exact test (fun u => u y = u z) rfl
      (fun u v hu hv => by simp [hu,hv])
      (fun c u hu => by simp [hu])
      (fun a ha => (heq a y z).mpr (h a ha)) x hx
  · intro y h x hx
    apply (hzero x y).mp
    exact test (fun u => u y = 0) rfl
      (fun u v hu hv => by simp [hu,hv])
      (fun c u hu => by simp [hu])
      (fun a ha => (hzero a y).mpr (h a ha)) x hx

