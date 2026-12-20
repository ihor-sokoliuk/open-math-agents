import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R2_H1_R1

/-!
Credit: @ihor-sokoliuk. A finite permutation returning each point to itself
at some p-power has p-power cycle lengths. Remove one orbit at a time.
The weight may be negative, as for the degree of a clopen piece.
-/

namespace OMA.WindowMass

open Function Finset

variable {I : Type} {p : ℕ} (σ : Equiv.Perm I)

lemma period (hp : p.Prime) (i : I) (moves : σ i ≠ i)
    (ret : ∃ k : ℕ, σ^[p^k] i = i) :
    ∃ a : ℕ, 0 < a ∧ minimalPeriod σ i = p^a := by
  obtain ⟨k, hk⟩ := ret
  have per : IsPeriodicPt σ (p^k) i := hk
  obtain ⟨a, _, h⟩ := (Nat.dvd_prime_pow hp).mp per.minimalPeriod_dvd
  refine ⟨a, Nat.pos_of_ne_zero ?_, h⟩
  intro z
  rw [z, pow_zero] at h
  exact moves (minimalPeriod_eq_one_iff_isFixedPt.mp h)

lemma weight_sum (hp : p.Prime) (moves : ∀ i, σ i ≠ i)
    (ret : ∀ i, ∃ k : ℕ, σ^[p^k] i = i)
    (w : I → ℤ) (inv : ∀ i, w (σ i) = w i)
    (s : Finset I) (stable : ∀ i ∈ s, σ i ∈ s) :
    (p : ℤ) ∣ ∑ i ∈ s, w i := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    let m := minimalPeriod σ i
    obtain ⟨a, ha, eq⟩ := period σ hp i (moves i) (ret i)
    have pos : 0 < m := by unfold m; rw [eq]; exact pow_pos hp.pos _
    have div : p ∣ m := by unfold m; rw [eq]; exact dvd_pow_self p ha.ne'
    have closes : σ^[m] i = i := isPeriodicPt_minimalPeriod σ i
    let A := (range m).image (fun j => σ^[j] i)
    have back : ∀ x, σ x ∈ A → x ∈ A := by
      intro x hx
      obtain ⟨j, hj, he⟩ := mem_image.mp hx
      have bound := mem_range.mp hj
      cases j with
      | zero =>
        change i = σ x at he
        refine mem_image.mpr ⟨m-1, mem_range.mpr (by omega), σ.injective ?_⟩
        rw [← iterate_succ_apply' σ (m-1) i, show (m-1).succ = m by omega, closes, he]
      | succ j =>
        rw [iterate_succ_apply'] at he
        exact mem_image.mpr ⟨j, mem_range.mpr (by omega), σ.injective he⟩
    have inside : A ⊆ s := by
      intro x hx
      obtain ⟨j, old, rfl⟩ := mem_image.mp hx
      clear old hx
      induction j with
      | zero => exact hi
      | succ j step =>
        rw [iterate_succ_apply']
        exact stable _ step
    have nonempty : A.Nonempty := ⟨i, mem_image.mpr ⟨0, mem_range.mpr pos, rfl⟩⟩
    have rem : (p : ℤ) ∣ ∑ x ∈ s \ A, w x := by
      apply ih _ (sdiff_ssubset inside nonempty)
      intro x hx
      obtain ⟨old, out⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨stable x old, fun e => out (back x e)⟩
    have it (j : ℕ) : w (σ^[j] i) = w i := by
      induction j with
      | zero => rfl
      | succ j step => rw [iterate_succ_apply', inv, step]
    have inj : Set.InjOn (fun j => σ^[j] i) (range m : Set ℕ) := by
      intro j hj k hk e
      exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp hj) (mem_range.mp hk)).mp e
    have orbit : ∑ x ∈ A, w x = (m : ℤ) * w i := by
      unfold A
      rw [sum_image inj]
      simp [it]
    rw [← sum_sdiff inside, orbit]
    exact dvd_add rem (dvd_mul_of_dvd_left (by exact_mod_cast div : (p : ℤ) ∣ (m : ℤ)) _)

end OMA.WindowMass

theorem OMA.solution : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro p hp I inst σ moves ret w inv
  exact OMA.WindowMass.weight_sum σ hp moves ret w inv Finset.univ (by simp)
