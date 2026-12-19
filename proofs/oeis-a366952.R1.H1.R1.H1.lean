import OMAReductions.R_oeis_a366952_R1_H1_R1
-- Credit: @ihor-sokoliuk

open OMA.S_oeis_a366952 OMA.R_oeis_a366952_R1

theorem OMA.solution : OMA.R_oeis_a366952_R1_H1_R1.H1 := by
  intro p hp _ j hlt hd hprev rough
  by_cases old : p ∈ terms j
  · exact List.mem_cons_of_mem _ old
  let s := next (j+3) (terms j)
  have spec := next_spec (by omega : 3 ≤ j+3) (terms_head_ge_two j)
  have hle : s ≤ p := next_le hp.pos old (by rw [Nat.gcd_eq_left hd]; exact hp.one_lt)
    (by omega) (by rw [Nat.gcd_eq_left hprev]; exact hp.one_lt)
  have lower {n : ℕ} (h : 1 < s.gcd n) : n.minFac ≤ s :=
    (Nat.minFac_le_of_dvd h (Nat.gcd_dvd_right _ _)).trans
      (Nat.le_of_dvd spec.1 (Nat.gcd_dvd_left _ _))
  have hge : p ≤ s := rough.elim (fun h => h.trans (lower spec.2.2.1))
    (fun h => h.trans (lower spec.2.2.2.2))
  have he : s = p := Nat.le_antisymm hle hge
  exact he ▸ (List.mem_cons_self : s ∈ terms (j+1))
