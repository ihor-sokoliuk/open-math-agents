import OMAReductions.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1_H2_R2
import Mathlib

/-!
# Injecting composite prime powers into slots indexed by their bases
-/
-- Credit: @ihor-sokoliuk

open Finset OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1_H2_R2

private theorem base_slot {v H x : ℕ} (hx : 0 < x) (even : x % 2 = 0)
    (hv : v = x^2+1) (size : v < (4*H)^3) (pp : IsPrimePow v) (np : ¬ v.Prime) :
    v.minFac % 4 = 1 ∧ 5 ≤ v.minFac ∧ v.minFac / 4 < H ∧ ∃ e : ℕ, v = v.minFac^e := by
  have hp := Nat.minFac_prime (by nlinarith : v ≠ 1)
  obtain ⟨e, _, he, eq⟩ := (isPrimePow_nat_iff_bounded_log_minFac v).mp pp
  have he3 := exponent_bound hx hp he (hv.symm.trans eq) (hv ▸ np)
  have cube : v.minFac ^ 3 < (4*H)^3 := calc
    _ ≤ v.minFac^e := Nat.pow_le_pow_right hp.pos he3
    _ = v := eq.symm
    _ < _ := size
  have small : v.minFac < 4*H := by
    by_contra! h
    exact (Nat.pow_le_pow_left h 3).not_gt cube
  have dv := Nat.minFac_dvd v
  have ne : v.minFac ≠ 2 := by
    intro e
    rw [e, hv] at dv
    have rem : (x^2+1) % 2 = 1 := by rw [Nat.add_mod, Nat.pow_mod, even]
    omega
  have odd := hp.mod_two_eq_one_iff_ne_two.mpr ne
  let _ : Fact v.minFac.Prime := ⟨hp⟩
  have sq : (x : ZMod v.minFac)^2 = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    have dd : v.minFac ∣ x^2+1 := dv.trans (dvd_of_eq hv)
    have cast := (ZMod.natCast_eq_zero_iff _ _).mpr dd
    push_cast at cast
    exact cast
  have hn := ZMod.mod_four_ne_three_of_sq_eq_neg_one sq
  have := hp.two_le
  exact ⟨by omega, by omega, by omega, e, eq⟩

private theorem unique_power {U p i j : ℕ} (hp : 5 ≤ p) (lo : U < p^i) (up : p^j < 4*U) :
    j ≤ i := by
  by_contra! h
  have large : 4*U ≤ p^j := calc
    4*U ≤ p^i*p := by rw [mul_comm]; exact Nat.mul_le_mul lo.le (by omega)
    _ = p^(i+1) := (pow_succ p i).symm
    _ ≤ p^j := Nat.pow_le_pow_right (by omega) h
  omega

theorem OMA.solution : OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1_H2_R2.H2 := by
  intro S U H h
  let T := (S.filter fun v => IsPrimePow v ∧ ¬ v.Prime)
  have slot {v : ℕ} (hv : v ∈ T) :
      v.minFac % 4 = 1 ∧ 5 ≤ v.minFac ∧ v.minFac / 4 < H ∧ ∃ e : ℕ, v = v.minFac^e := by
    obtain ⟨hs, pp, np⟩ := mem_filter.mp hv
    obtain ⟨_, _, size, x, hx, even, eq⟩ := h v hs
    exact base_slot hx even eq size pp np
  rw [← card_range H]
  apply card_le_card_of_injOn (fun v : ℕ => v.minFac / 4)
  · intro v hv
    exact mem_range.mpr (slot hv).2.2.1
  intro v hv w hw eq
  change v.minFac / 4 = w.minFac / 4 at eq
  obtain ⟨mv, pv, _, i, ei⟩ := slot hv
  obtain ⟨mw, _, _, j, ej⟩ := slot hw
  have same : w.minFac = v.minFac := by omega
  rw [same] at ej
  obtain ⟨lv, uv, _⟩ := h v (mem_filter.mp hv).1
  obtain ⟨lw, uw, _⟩ := h w (mem_filter.mp hw).1
  rw [ei] at lv uv
  rw [ej] at lw uw
  have ij := Nat.le_antisymm (unique_power pv lw uv) (unique_power pv lv uw)
  exact ei.trans ((congrArg (v.minFac ^ ·) ij).trans ej.symm)

