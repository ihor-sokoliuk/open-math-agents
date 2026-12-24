import OMAReductions.R_opg_jorgensens_conjecture_R1_H2_R2_H2_R1

/-!
# A separating external neighborhood

Credit: @ihor-sokoliuk

A walk starting in C and avoiding all its exterior neighbors stays in C.
This argument does not require connectivity of C itself.
-/

open OMA.S_opg_jorgensens_conjecture SimpleGraph

namespace OutsideBranch

lemma closed_walk {W : Type} {H : SimpleGraph W} {P : W → Prop}
    (step : ∀ x y, P x → H.Adj x y → P y) {u v : W}
    (w : H.Walk u v) (hu : P u) : P v := by
  induction w with
  | nil => exact hu
  | cons edge _ ih => exact ih (step _ _ hu edge)

end OutsideBranch

theorem OMA.solution : OMA.R_opg_jorgensens_conjecture_R1_H2_R2_H2_R1.H2 := by
  classical
  rintro V _ G k hk C ⟨u, hu⟩ ⟨z, hz, miss⟩ N
  have hun : u ∉ N := fun h ↦ h.1 hu
  have hzn : z ∉ N := by
    rintro ⟨_, x, hx, he⟩
    exact miss x hx he
  have sep : ¬ (G.induce {v | v ∉ N}).Connected := by
    intro hc
    obtain ⟨w⟩ := hc.preconnected ⟨u, hun⟩ ⟨z, hzn⟩
    apply hz
    apply OutsideBranch.closed_walk (P := fun a : {v : V // v ∉ N} ↦ a.1 ∈ C) _ w hu
    intro x y hx hxy
    by_contra h
    exact y.property ⟨h, x.1, hx, hxy⟩
  refine ⟨?_, sep⟩
  by_contra! h
  have hcard : N.toFinset.card < k := by
    rwa [← Set.ncard_eq_toFinset_card']
  apply sep
  have eq : {v : V | v ∉ N} = {v : V | v ∉ N.toFinset} := by
    ext v
    exact not_congr (Set.mem_toFinset (s := N) (a := v)).symm
  rw [eq]
  exact hk.2 N.toFinset hcard

