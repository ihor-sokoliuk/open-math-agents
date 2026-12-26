import OMAReductions.R_OeisA259667_conjecture_2_R2_H2_R2

-- Step OeisA259667.conjecture_2.R2.H2.R2.H1
-- Credit: @ihor-sokoliuk

/-!
Refine @julianibarz's period argument in fourPeriod
(reductions/OeisA259667.conjecture_2.R2.lean, PR #102163) by retaining the
first nonconstant digit and iterating the resulting shift for any multiplier.
-/

theorem OMA.solution : OMA.R_OeisA259667_conjecture_2_R2_H2_R2.H1 := by
  have base : ∀ w : ℕ, ∃ b : ℕ, 4 ^ (3 ^ w) = 1 + 3 ^ (w+1) * (1 + 3*b) := by
    intro w
    induction w with
    | zero => exact ⟨0, by norm_num⟩
    | succ w ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨b + 3 ^ w * (1 + 3*b) ^ 2 + 3 ^ (2*w) * (1 + 3*b) ^ 3, ?_⟩
      rw [pow_succ 3 w, pow_mul, hb]
      ring
  have small : ∀ u : ℕ, ∃ q : ℕ, 4 ^ u = 1 + 3*q := by
    intro u
    induction u with
    | zero => exact ⟨0, by norm_num⟩
    | succ u ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨1 + 4*q, by rw [pow_succ, hq]; ring⟩
  intro w u a
  have once : ∀ v : ℕ, ∃ r : ℕ, 4 ^ (v + 3 ^ w) = 4 ^ v + 3 ^ (w+1) + 3 ^ (w+2) * r := by
    intro v
    obtain ⟨b, hb⟩ := base w
    obtain ⟨q, hq⟩ := small v
    refine ⟨q + b + 3*q*b, ?_⟩
    rw [pow_add, hb, hq]
    ring
  induction a with
  | zero => exact ⟨0, by simp⟩
  | succ a ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨r, hr⟩ := once (u + 3 ^ w * a)
    refine ⟨s + r, ?_⟩
    rw [Nat.mul_succ, ← Nat.add_assoc, hr, hs]
    ring
