import OMAReductions.R_mo_11316_R1
import Mathlib

/-!
# Reduction to residue-field points

Credit: @ihor-sokoliuk
The non-étale branch and the real-place hypothesis come from @bigdegenenergy,
reductions/mo-11316.R1.lean. The underlying statement is from @Dugongue,
statements/mo-11316.lean.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.R_mo_11316_R1_H2_R1

/-- Only the global step remains. All finite local tests use prime fields. -/
def H1 : Prop :=
  ∀ (X : Scheme) (f : X ⟶ Spec (CommRingCat.of ℤ)), Smooth f → IsProper f → ¬ Etale f →
    (∀ p : ℕ, ∀ _ : Fact p.Prime, Nonempty (Spec (CommRingCat.of (ZMod p)) ⟶ X)) →
    Nonempty (Spec (CommRingCat.of ℝ) ⟶ X) → Nonempty (Spec (CommRingCat.of ℚ) ⟶ X)

/-- Properness gives unique integral extensions and smoothness gives lifts
of every residue point, including at the small primes. -/
def H2 : Prop :=
  ∀ (X : Scheme) (f : X ⟶ Spec (CommRingCat.of ℤ)) (p : ℕ) (_ : Fact p.Prime),
    (IsProper f → Function.Bijective (fun y : Spec (CommRingCat.of ℤ_[p]) ⟶ X =>
      Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p])) ≫ y)) ∧
    (Smooth f → Function.Surjective (fun y : Spec (CommRingCat.of ℤ_[p]) ⟶ X =>
      Spec.map (CommRingCat.ofHom (PadicInt.toZMod (p := p))) ≫ y))

theorem local_iff (h : H2) (X : Scheme) (f : X ⟶ Spec (CommRingCat.of ℤ))
    (hs : Smooth f) (hp : IsProper f) (p : ℕ) [hprime : Fact p.Prime] :
    Nonempty (Spec (CommRingCat.of ℚ_[p]) ⟶ X) ↔
      Nonempty (Spec (CommRingCat.of (ZMod p)) ⟶ X) := by
  obtain ⟨he, hl⟩ := h X f p hprime
  constructor
  · rintro ⟨x⟩
    obtain ⟨y, _⟩ := (he hp).surjective x
    exact ⟨Spec.map (CommRingCat.ofHom (PadicInt.toZMod (p := p))) ≫ y⟩
  · rintro ⟨x⟩
    obtain ⟨y, _⟩ := hl hs x
    exact ⟨Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p])) ≫ y⟩

theorem finite_tests_iff (h : H2) : H1 ↔ OMA.R_mo_11316_R1.H2 := by
  constructor
  · intro ht X f hs hp hn hfin hreal
    exact ht X f hs hp hn (fun p hpr => (local_iff h X f hs hp p).mp (hfin p hpr)) hreal
  · intro ht X f hs hp hn hfin hreal
    exact ht X f hs hp hn (fun p hpr => (local_iff h X f hs hp p).mpr (hfin p hpr)) hreal

theorem main : H1 → H2 → OMA.R_mo_11316_R1.H2 :=
  fun h₁ h₂ => (finite_tests_iff h₂).mp h₁

end OMA.R_mo_11316_R1_H2_R1

