import OMAReductions.R_oeis_a029790_R1_H2_R1_H2_R2
import Mathlib

/-!
# Exact propagation of the square and cube carries

At the new decimal place both binomial expansions have only one
term not divisible by the place value. Higher input digits leave
all previously emitted output digits unchanged.
-/
-- Credit: @ihor-sokoliuk

theorem OMA.solution : OMA.R_oeis_a029790_R1_H2_R1_H2_R2.H2 := by
  intro r u a C D X Y hu hC hD step
  induction r with
  | zero => simp [hu,hC,hD]
  | succ r ih =>
    obtain ⟨c,d,low⟩ := ih (fun i hi => step i (by omega))
    obtain ⟨su,sx,sy,sc,sd⟩ := step r (by omega)
    have sq : (u (r+1))^2 / 10^r = X r := by
      rw [su, show (u r + 10^r * a r)^2 =
        (u r)^2 + 10^r * (2*u r*a r + a r^2*10^r) by ring,
        Nat.add_mul_div_left _ _ (by positivity : 0 < 10^r), sx,c]
      ring
    have cube : (u (r+1))^3 / 10^r = Y r := by
      rw [su, show (u r + 10^r * a r)^3 =
        (u r)^3 + 10^r * (3*u r^2*a r + 3*u r*a r^2*10^r + a r^3*(10^r)^2) by ring,
        Nat.add_mul_div_left _ _ (by positivity : 0 < 10^r), sy,d]
      ring
    refine ⟨?_,?_,?_⟩
    · rw [pow_succ 10 r, ← Nat.div_div_eq_div_mul, sq, sc]
    · rw [pow_succ 10 r, ← Nat.div_div_eq_div_mul, cube, sd]
    intro i hi
    by_cases eq : i = r
    · subst i
      rw [sq,cube]
      exact ⟨rfl,rfl⟩
    have keep (e : ℕ) :
        (u (r+1))^e / 10^i % 10 = (u r)^e / 10^i % 10 := by
      have same : u (r+1) ≡ u r [MOD 10^i * 10] := by
        rw [su, ← pow_succ]
        have div : 10^(i+1) ∣ 10^r * a r :=
          dvd_mul_of_dvd_left (Nat.pow_dvd_pow 10 (by omega)) _
        exact (Nat.ModEq.refl (u r)).add (Nat.modEq_zero_iff_dvd.mpr div)
      simpa only [Nat.mod_mul_right_div_self] using
        congrArg (fun t : ℕ => t / 10^i) (same.pow e)
    rw [keep 2,keep 3]
    exact low i (by omega)

