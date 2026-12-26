import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H1_R2

-- Step ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1.H2.R2.H1.R2.H1
-- Credit: @ihor-sokoliuk

open SimpleGraph

/-- Swap i and j on the union of all bichromatic components meeting N
at color i. Saturation of the new coloring then supplies the endpoint
of color j in one of those same components. -/
theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H1_R2.H1 := by
  classical
  intro V G k D N sub full c proper i j _ P
  let A : V → Prop := fun x =>
    ∃ u : P, u.val ∈ N ∧ c u = i ∧
      ∃ hx : x ∈ P, (G.induce P).Reachable u ⟨x, hx⟩
  have closed : ∀ x y, A x → y ∈ D → G.Adj x y → (c y = i ∨ c y = j) → A y := by
    rintro x y ⟨u, hu, hui, hx, path⟩ hy hxy cy
    have hy' : y ∈ P := ⟨hy, cy⟩
    have edge : (G.induce P).Adj ⟨x, hx⟩ ⟨y, hy'⟩ := hxy
    exact ⟨u, hu, hui, hy', path.trans edge.reachable⟩
  let f : V → Fin k := fun x => if A x then Equiv.swap i j (c x) else c x
  have same : ∀ x y, A x → y ∈ D → G.Adj x y → f y = Equiv.swap i j (c y) := by
    intro x y hx hy ha
    by_cases h : A y
    · exact if_pos h
    have hne : ¬(c y = i ∨ c y = j) := fun he => h (closed x y hx hy ha he)
    rw [show f y = c y from if_neg h]
    exact (Equiv.swap_apply_of_ne_of_ne (not_or.mp hne).1 (not_or.mp hne).2).symm
  have good : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → f x ≠ f y := by
    intro x hx y hy ha
    have hn := proper x hx y hy ha
    have hs := (Equiv.swap i j).injective.ne hn
    by_cases ax : A x
    · rw [show f x = Equiv.swap i j (c x) from if_pos ax, same x y ax hy ha]
      exact hs
    by_cases ay : A y
    · rw [show f y = Equiv.swap i j (c y) from if_pos ay, same y x ay hx ha.symm]
      exact hs
    simpa [f, ax, ay] using hn
  obtain ⟨v, hv, hf⟩ := full f good i
  have av : A v := by
    by_contra h
    have hvi : c v = i := by simpa [f, h] using hf
    have hp : v ∈ P := ⟨sub hv, Or.inl hvi⟩
    exact h ⟨⟨v, hp⟩, hv, hvi, hp, .rfl⟩
  have hvj : c v = j := by
    apply (Equiv.swap i j).injective
    rw [Equiv.swap_apply_right]
    simpa [f, av] using hf
  obtain ⟨u, hu, hui, hv', path⟩ := av
  exact ⟨u, ⟨v, hv'⟩, hu, hv, hui, hvj, path⟩
