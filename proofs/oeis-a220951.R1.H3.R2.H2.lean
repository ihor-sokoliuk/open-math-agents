import OMAReductions.R_oeis_a220951_R1_H3_R2
import Mathlib

/-!
# First hits and return tables for a finite dynamical system
-/
-- Credit: @ihor-sokoliuk

open Function

variable {α : Type} {f : α → α} {x y : α}

private theorem distinct_before {h i j : ℕ} (hit : f^[h] x = y)
    (first : ∀ n < h, f^[n] x ≠ y) (ij : i < j) (jh : j ≤ h) :
    f^[i] x ≠ f^[j] x := by
  intro eq
  apply first (h - j + i) (by omega)
  rw [iterate_add_apply, eq, ← iterate_add_apply, Nat.sub_add_cancel jh, hit]

variable [Fintype α]

private theorem first_bound {h : ℕ} (hit : f^[h] x = y)
    (first : ∀ n < h, f^[n] x ≠ y) : h < Fintype.card α := by
  let v : Fin (h + 1) → α := fun i => f^[i.val] x
  have inj : Injective v := by
    intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt | e | gt
    · exact (distinct_before hit first lt (by omega) eq).elim
    · exact e
    · exact (distinct_before hit first gt (by omega) eq.symm).elim
  have bound := Fintype.card_le_of_injective v inj
  rw [Fintype.card_fin] at bound
  omega

private theorem return_table {d : ℕ} (bound : d ≤ Fintype.card α)
    (test : ∀ t ≤ Fintype.card α, f^[t] y = y ↔ d ∣ t) :
    d = minimalPeriod f y := by
  apply Nat.dvd_antisymm
  · exact (test _ minimalPeriod_le_card).mp iterate_minimalPeriod
  · exact isPeriodicPt_iff_minimalPeriod_dvd.mp ((test _ bound).mpr (dvd_refl _))

theorem OMA.solution : OMA.R_oeis_a220951_R1_H3_R2.H2 := by
  classical
  intro α _ f x y j
  constructor
  · intro hit
    have ex : ∃ n : ℕ, f^[n] x = y := ⟨j, hit⟩
    let h := Nat.find ex
    have hh : f^[h] x = y := Nat.find_spec ex
    have first : ∀ n < h, f^[n] x ≠ y := fun _ hn => Nat.find_min ex hn
    have le : h ≤ j := Nat.find_min' ex hit
    refine ⟨h, first_bound hh first, hh, first, minimalPeriod f y,
      minimalPeriod_le_card, fun _ _ => isPeriodicPt_iff_minimalPeriod_dvd, le, ?_⟩
    apply isPeriodicPt_iff_minimalPeriod_dvd.mp
    change f^[j - h] y = y
    calc
      _ = f^[j - h] (f^[h] x) := by rw [hh]
      _ = y := by rw [← iterate_add_apply, Nat.sub_add_cancel le, hit]
  · rintro ⟨h, _, hit, _, d, hd, test, le, div⟩
    rw [return_table hd test] at div
    have ret : f^[j - h] y = y := isPeriodicPt_iff_minimalPeriod_dvd.mpr div
    rw [← Nat.sub_add_cancel le, iterate_add_apply, hit, ret]

