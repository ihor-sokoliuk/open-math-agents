import OMAReductions.R_mo_282159_R1_H1_R1

-- Credit: @ihor-sokoliuk

/-! # One-step congruence with a nonzero floor remainder allowed -/

theorem OMA.solution : OMA.R_mo_282159_R1_H1_R1.H1 := by
  intro n d A q _ hq P C T
  have hdiv : (q : ℤ) ∣ (n : ℤ) + 1 := by exact_mod_cast hq
  have hr : ((P % n : ℕ) : ℤ) + (n : ℤ) * ((P / n : ℕ) : ℤ) = (P : ℤ) := by
    exact_mod_cast Nat.mod_add_div P n
  have hc : (C : ℤ) ≡ T [ZMOD (q : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have he : T - (C : ℤ) = ((n : ℤ) + 1) * -((P / n : ℕ) : ℤ) := by
      dsimp only [T, C]
      rw [Nat.cast_add]
      linarith
    rw [he]
    exact dvd_mul_of_dvd_left hdiv _
  refine ⟨hc, ?_⟩
  have h := (hc.mul (hc.add_right (d : ℤ))).dvd_iff
  exact_mod_cast h
