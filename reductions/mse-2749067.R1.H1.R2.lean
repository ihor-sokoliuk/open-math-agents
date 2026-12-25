import OMAReductions.R_mse_2749067_R1

/-!
# Complementary factorial tests beyond the first three shifts

The Wilson-prime branch and the existing residue tests follow @Value-DD,
R1, PR 68474. The surviving candidates additionally pass a finite set
of prime-offset tests at every index m with no upper bound on m.
-/
namespace OMA.R_mse_2749067_R1_H1_R2

/-- The residual Wilson candidates pass every new witness prime up to 2m. -/
def H1 : Prop := ∀ m x : ℕ, 20 ≤ m → (m+1).Prime → (m+1)^2 ∣ m.factorial+1 →
  (∀ q : ℕ, q.Prime → (q=m+2 ∨ q=m+3) → q%8=1 ∨ q%8=7) →
  (∀ r : ℕ, 3 ≤ r → r < m → (m+r+1).Prime →
    let F : ZMod (m+r+1) := r.factorial
    IsSquare (F*(F+(-1)^(r+1)))) →
  m.factorial ≠ 100*x^2+20*x

/-- Any larger prime gives exactly the square test on the short reversed
tail. In particular a witness in the finite search window rules out m. -/
def H2 : Prop := ∀ m r : ℕ, (m+r+1).Prime →
  let F : ZMod (m+r+1) := r.factorial
  IsSquare ((m.factorial : ZMod (m+r+1))+1) ↔ IsSquare (F*(F+(-1)^(r+1)))

theorem main : H1 → H2 → OMA.R_mse_2749067_R1.H1 := by
  intro residual test m x hm hp hw h8 he
  apply residual m x hm hp hw h8 _ he
  intro r _ _ hq
  apply (test m r hq).mp
  refine ⟨10*(x : ZMod (m+r+1))+1,?_⟩
  have hh := congrArg (fun n : ℕ => (n : ZMod (m+r+1))) he
  push_cast at hh
  rw [hh]
  ring

end OMA.R_mse_2749067_R1_H1_R2
