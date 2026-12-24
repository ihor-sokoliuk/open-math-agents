import OMAReductions.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R3

/-!
# A saturated witness for a failed one-vertex extension

Credit: @ihor-sokoliuk

A color not appearing among the active neighbors preserves properness.
Failure must therefore occur inside a palette, and the witness must
include the newly colored vertex.
-/

open OMA.S_opg_degenerate_colorings_of_planar_graphs Finset
open scoped Classical

theorem OMA.solution : OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R3.H2 := by
  intro n G good S v f c hv hf hc fail
  obtain ⟨hp, hd⟩ := hf
  let g := Function.update f v c
  have gv : g v = c := Function.update_self _ _ _
  have old (x : Fin n) (hx : x ≠ v) : g x = f x := Function.update_of_ne hx _ _
  have fresh (x : Fin n) (hx : x ∈ S) (ha : G.Adj v x) : f x ≠ c :=
    fun h ↦ hc (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, ha⟩, h⟩)
  have proper : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → g x ≠ g y := by
    intro x hx y hy h
    by_cases ex : x = v
    · subst x
      rw [gv, old _ h.ne.symm]
      exact Ne.symm (fresh _ hy h)
    by_cases ey : y = v
    · subst y
      rw [old _ h.ne, gv]
      exact fresh _ hx h.symm
    rw [old _ ex, old _ ey]
    exact hp _ (mem_erase.mpr ⟨ex, hx⟩) _ (mem_erase.mpr ⟨ey, hy⟩) h
  by_contra none
  apply fail
  refine ⟨proper, ?_⟩
  intro K hk hk' T hT hne
  change ∀ x ∈ T, x ∈ S ∧ g x ∈ K at hT
  have sub : T ⊆ S := fun x hx ↦ (hT x hx).1
  have orig (x : Fin n) (hx : x ∈ T) (e : x ≠ v) : f x ∈ K := by
    rw [← old _ e]
    exact (hT _ hx).2
  by_cases hvt : v ∈ T
  swap
  · apply hd K hk hk' T _ hne
    intro x hx
    have h : x ≠ v := ne_of_mem_of_not_mem hx hvt
    exact ⟨mem_erase.mpr ⟨h, sub hx⟩, orig _ hx h⟩
  have hvc := (hT _ hvt).2
  rw [gv] at hvc
  by_contra! hmin
  have large (x : Fin n) (hx : x ∈ T) : K.card ≤ (T.filter (G.Adj x)).card := by
    have := hmin x hx
    omega
  have two : 2 ≤ K.card := by
    obtain ⟨x, hx⟩ := card_pos.mp (hk.trans (large v hvt))
    obtain ⟨hxt, ha⟩ := mem_filter.mp hx
    have hdiff := proper v hv x (sub hxt) ha
    by_contra! h
    exact hdiff (card_le_one.mp (by omega : K.card ≤ 1) _ (hT v hvt).2 _ (hT x hxt).2)
  exact none ⟨K, T, sub, hvt, hvc, two, hk', orig, large⟩

