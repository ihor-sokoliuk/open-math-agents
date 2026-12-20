import OMAReductions.R_OeisA262824_conjecture_1_R2_H2_R2

/-!
# Removing the square coordinate

The inverse to forgetting the square coordinate takes the natural square root
of the residual. The inequality on the cube sum excludes truncated subtraction.
-/
-- Credit: @ihor-sokoliuk

open Finset

theorem OMA.solution : OMA.R_OeisA262824_conjecture_1_R2_H2_R2.H2 := by
  intro m n N hn X Y Z
  let c (z y x : ℕ) := x^3 + 2*y^3 + m*z^3
  refine card_nbij'
    (fun t => (t.1, t.2.1, t.2.2.1))
    (fun u => (u.1, u.2.1, u.2.2, Nat.sqrt (n - c u.1 u.2.1 u.2.2))) ?_ ?_ ?_ ?_
  · rintro ⟨z, y, x, w⟩ ht
    simp only [mem_coe, mem_filter, mem_product] at ht ⊢
    obtain ⟨⟨hz, hy, hx, _⟩, he⟩ := ht
    have hw : n - (x^3 + 2*y^3 + m*z^3) = w^2 := by omega
    exact ⟨⟨hz, hy, hx⟩, by omega, by rw [hw, Nat.sqrt_eq']⟩
  · rintro ⟨z, y, x⟩ ht
    simp only [mem_coe, mem_filter, mem_product, mem_range, c] at ht ⊢
    obtain ⟨⟨hz, hy, hx⟩, hle, hs⟩ := ht
    have hw := Nat.sqrt_le_self (n - (x^3 + 2*y^3 + m*z^3))
    exact ⟨⟨hz, hy, hx, by omega, by omega⟩, by omega⟩
  · rintro ⟨z, y, x, w⟩ ht
    have he := (mem_filter.mp ht).2
    change w^2 + x^3 + 2*y^3 + m*z^3 = n at he
    have hw : n - c z y x = w^2 := by dsimp [c]; omega
    change (z, y, x, Nat.sqrt (n - c z y x)) = (z, y, x, w)
    rw [hw, Nat.sqrt_eq']
  · exact fun _ _ => rfl
