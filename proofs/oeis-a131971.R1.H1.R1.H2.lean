import OMAReductions.R_oeis_a131971_R1_H1_R1
import Mathlib

/-!
# Modular inversion on a finite family of triples
-/
-- Credit: @ihor-sokoliuk

open Finset

theorem OMA.solution : OMA.R_oeis_a131971_R1_H1_R1.H2 := by
  intro m hm S hs f back
  have solve (y w : ℕ) (hw : w < m) :
      (y + ((w + m - y % m) % m)) % m = w := by
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod y m (w + m - y % m),
      Nat.add_sub_of_le (show y % m ≤ w + m by have := Nat.mod_lt y hm; omega),
      Nat.add_mod_right, Nat.mod_eq_of_lt hw]
  have right (z : ℕ × ℕ × ℕ) (hz : z.2.2 < m) : f (back z) = z := by
    rcases z with ⟨u, v, w⟩
    exact Prod.ext rfl (Prod.ext rfl (solve (v + u) w hz))
  have left (x : ℕ × ℕ × ℕ) (hx : x ∈ S) : back (f x) = x := by
    rcases x with ⟨u, v, w⟩
    let r := ((w + v + u) % m + m - (w + v) % m) % m
    have he : w + v + r ≡ w + v + u [MOD m] :=
      solve (w + v) ((w + v + u) % m) (Nat.mod_lt _ hm)
    have hu : r = u := (he.add_left_cancel' (w + v)).eq_of_lt_of_lt
      (Nat.mod_lt _ hm) (hs _ hx)
    exact Prod.ext hu rfl
  refine ⟨card_image_of_injOn ?_, ?_, left⟩
  · intro x hx y hy e
    exact (left x hx).symm.trans ((congrArg back e).trans (left y hy))
  · intro z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact ⟨Nat.mod_lt _ hm, (left _ hx).symm ▸ hx⟩
    · rintro ⟨hz, hback⟩
      exact mem_image.mpr ⟨back z, hback, right z hz⟩

