import OMAReductions.R_opg_switching_reconstruction_conjecture_R1_H2_R1_H2_R2

-- Step opg-switching-reconstruction-conjecture.R1.H2.R1.H2.R2.H1
-- Credit: @ihor-sokoliuk
-- Uses switch_adj from https://github.com/lefttosolve2/open-math-agents/pull/179843

/-! Recover the pair of switched vertices by testing adjacency to a vertex
outside both pairs. A singleton fiber has weight two, a mutual pair has
two members of weight one. Summing gives the exact formula. -/

open OMA.S_opg_switching_reconstruction_conjecture
open scoped Classical

namespace OMA.SwitchFibers

open OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R1

variable {V : Type} [Fintype V] [DecidableEq V]

lemma outside (large : 5 ≤ Fintype.card V) (a b c d : V) :
    ∃ z, z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d := by
  have one := Finset.card_insert_le c ({d} : Finset V)
  have two := Finset.card_insert_le b ({c,d} : Finset V)
  have three := Finset.card_insert_le a ({b,c,d} : Finset V)
  have lt : ({a,b,c,d} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    rw [Finset.card_singleton] at one
    omega
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  exact ⟨z, by simpa using hz⟩

lemma commute_switch (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    switch (switch G a) b = switch (switch G b) a := by
  ext x y
  simp only [switch_adj]
  by_cases xy : x = y <;> by_cases ha : x = a ∨ y = a <;>
    by_cases hb : x = b ∨ y = b <;> simp [xy, ha, hb]

lemma endpoint (G : SimpleGraph V) [DecidableRel G.Adj] (large : 5 ≤ Fintype.card V)
    (a b c d : V) (ab : a ≠ b) (ac : a ≠ c)
    (eq : switch (switch G a) b = switch (switch G c) d) :
    a = d := by
  obtain ⟨z, za, zb, zc, zd⟩ := outside large a b c d
  by_contra ad
  have test : (switch (switch G a) b).Adj a z ↔ (switch (switch G c) d).Adj a z := by
    rw [eq]
  simp [switch_adj, Ne.symm za, ab, ac, ad, zb, zc, zd] at test

theorem fiber_iff (G : SimpleGraph V) [DecidableRel G.Adj] (large : 5 ≤ Fintype.card V)
    (f : V → V) (ne : ∀ x, x ≠ f x) (x y : V) :
    switch (switch G x) (f x) = switch (switch G y) (f y) ↔
      x = y ∨ x = f y ∧ y = f x := by
  constructor
  · intro h
    by_cases e : x = y
    · exact Or.inl e
    exact Or.inr ⟨endpoint G large _ _ _ _ (ne x) e h,
      endpoint G large _ _ _ _ (ne y) (Ne.symm e) h.symm⟩
  · rintro (rfl | ⟨e, d⟩)
    · rfl
    rw [← e, ← d]
    exact commute_switch G x y

theorem count_fibers {W : Type} [DecidableEq W] (g : V → W) (f : V → V)
    (ne : ∀ x, x ≠ f x)
    (same : ∀ x y, g x = g y ↔ x = y ∨ x = f y ∧ y = f x) :
    2 * (Finset.univ.image g).card =
      Fintype.card V + (Finset.univ.filter (fun x => f (f x) ≠ x)).card := by
  let w := fun x : V => 1 + (if f (f x) ≠ x then 1 else 0 : ℕ)
  have fiber (y : W) (hy : y ∈ Finset.univ.image g) :
      (∑ i ∈ Finset.univ with g i = y, w i) = 2 := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    by_cases h : f (f x) = x
    · have eq : Finset.univ.filter (fun i => g i = g x) = {x, f x} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, same, Finset.mem_insert,
          Finset.mem_singleton]
        grind
      rw [eq, Finset.sum_insert (by simpa using ne x), Finset.sum_singleton]
      simp [w, h]
    · have eq : Finset.univ.filter (fun i => g i = g x) = {x} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, same, Finset.mem_singleton]
        grind
      rw [eq, Finset.sum_singleton]
      simp [w, h]
  have maps : ∀ i ∈ (Finset.univ : Finset V), g i ∈ Finset.univ.image g :=
    fun i hi => Finset.mem_image_of_mem g hi
  calc
    _ = ∑ _y ∈ Finset.univ.image g, 2 := by simp [mul_comm]
    _ = ∑ y ∈ Finset.univ.image g, ∑ i ∈ Finset.univ with g i = y, w i :=
      Finset.sum_congr rfl (fun y hy => (fiber y hy).symm)
    _ = ∑ i, w i := Finset.sum_fiberwise_of_maps_to maps w
    _ = _ := by
      simp only [w, Finset.sum_add_distrib, Finset.sum_boole]
      simp

end OMA.SwitchFibers

theorem OMA.solution : OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R1_H2_R2.H1 := by
  intro V _ _ G _ large f ne
  exact OMA.SwitchFibers.count_fibers (fun x => switch (switch G x) (f x)) f ne
    (OMA.SwitchFibers.fiber_iff G large f ne)
