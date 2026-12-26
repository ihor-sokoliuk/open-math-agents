import OMAReductions.R_SierpinskiNumber_prime_sierpinski_problem_R1
import Mathlib

/-!
# Two symbolic base-three certificates for the prime Sierpiński problem

Use the PrimeGrid exponents from the previous fixed-exponent reduction.
For these moduli the Proth test to base three is necessary as well as
sufficient, by quadratic reciprocity. Only the two modular iterations
remain to be evaluated. The equivalences concern the fixed witnesses,
whereas the parent permits arbitrary witnesses.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_SierpinskiNumber_prime_sierpinski_problem_R1_H2_R2

/-- The remaining computation for 90527. -/
def H1 : Prop :=
  ∀ k n : ℕ, k = 90527 → n = 9162167 →
    let N := k * 2 ^ n + 1
    Nat.iterate (fun x : ZMod N => x * x) (n - 1) ((3 : ZMod N) ^ k) = -1

/-- The remaining computation for 168451. -/
def H2 : Prop :=
  ∀ k n : ℕ, k = 168451 → n = 19375200 →
    let N := k * 2 ^ n + 1
    Nat.iterate (fun x : ZMod N => x * x) (n - 1) ((3 : ZMod N) ^ k) = -1

/-- A Proth criterion in which the odd-part exponent may already
have been absorbed into the residue b. -/
def H3 : Prop :=
  ∀ k n : ℕ, 0 < k → 0 < n → k < 2 ^ n →
    let N := k * 2 ^ n + 1
    ∀ b : ZMod N, b ^ (2 ^ (n - 1)) = -1 → N.Prime

theorem squares (N r : ℕ) (b : ZMod N) :
    Nat.iterate (fun x : ZMod N => x * x) r b = b ^ (2 ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul, pow_two]

theorem nonsquare_two : ∀ y : ZMod 3, (2 : ZMod 3) ≠ y * y := by decide

/-- At primes congruent to five modulo twelve, Euler's criterion and
quadratic reciprocity make 3 a fixed witness. -/
theorem base_three {N : ℕ} (prime : N.Prime) (h4 : N % 4 = 1) (h3 : N % 3 = 2) :
    (3 : ZMod N) ^ (N / 2) = -1 := by
  have : Fact N.Prime := ⟨prime⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have two : legendreSym 3 2 = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    rintro ⟨x, h⟩
    exact nonsquare_two x (by simpa using h)
  have ns : legendreSym N 3 = -1 := by
    have reci := legendreSym.quadratic_reciprocity_one_mod_four h4 (by decide : 3 ≠ 2)
    have rem : (N : ℤ) % (3 : ℕ) = 2 := by omega
    have h := legendreSym.mod 3 N
    rw [rem, two] at h
    norm_num at reci
    exact reci.symm.trans h
  have h := legendreSym.eq_pow N 3
  rw [ns] at h
  simpa only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] using h.symm

theorem four (k n : ℕ) (hn : 2 ≤ n) : (k * 2 ^ n + 1) % 4 = 1 := by
  have dvd : 4 ∣ k * 2 ^ n := dvd_mul_of_dvd_right
    (show (2 : ℕ) ^ 2 ∣ 2 ^ n from pow_dvd_pow 2 hn) _
  omega

theorem three (k n : ℕ)
    (parity : (k % 3 = 2 ∧ Odd n) ∨ (k % 3 = 1 ∧ Even n)) :
    (k * 2 ^ n + 1) % 3 = 2 := by
  have evenpow (r : ℕ) : 2 ^ (2 * r) ≡ 1 [MOD 3] := by
    rw [pow_mul]
    simpa only [one_pow] using (show (2 : ℕ) ^ 2 ≡ 1 [MOD 3] by decide).pow r
  rcases parity with ⟨hk, r, rfl⟩ | ⟨hk, r, rfl⟩
  · rw [pow_succ]
    have h := (((evenpow r).mul_right 2).mul_left k).add_right 1
    have goal : k * (2 ^ (2 * r) * 2) + 1 ≡ 2 [MOD 3] :=
      h.trans (by unfold Nat.ModEq; omega)
    exact goal
  · rw [← two_mul]
    have h := ((evenpow r).mul_left k).add_right 1
    have goal : k * 2 ^ (2 * r) + 1 ≡ 2 [MOD 3] :=
      h.trans (by unfold Nat.ModEq; omega)
    exact goal

/-- The iteration is exactly the fixed-exponent primality question. -/
theorem criterion (proth : H3) (k n : ℕ) (hk : 0 < k) (hn : 2 ≤ n)
    (small : k < 2 ^ n) (parity : (k % 3 = 2 ∧ Odd n) ∨ (k % 3 = 1 ∧ Even n)) :
    (let N := k * 2 ^ n + 1
    Nat.iterate (fun x : ZMod N => x * x) (n - 1) ((3 : ZMod N) ^ k) = -1) ↔ (k * 2 ^ n + 1).Prime := by
  let N := k * 2 ^ n + 1
  change Nat.iterate (fun x : ZMod N => x * x) (n - 1) ((3 : ZMod N) ^ k) = -1 ↔ N.Prime
  rw [squares]
  constructor
  · exact proth k n hk (by omega) small _
  · intro prime
    have half : N / 2 = k * 2 ^ (n - 1) := by
      have eq : N = k * 2 ^ (n - 1) * 2 + 1 := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      omega
    rw [← pow_mul, ← half]
    exact base_three prime (four k n hn) (three k n parity)

/-- Only a small lower bound on the exponent is used in checking the size. -/
theorem size_bound {k n : ℕ} (h : k < 262144) (hn : 18 ≤ n) : k < 2 ^ n :=
  lt_of_lt_of_le (show k < 2 ^ 18 from h) (Nat.pow_le_pow_right (by decide : 0 < 2) hn)

theorem fixed (proth : H3) (K E : ℕ) (hk : 0 < K) (hn : 2 ≤ E)
    (small : K < 262144) (large : 18 ≤ E)
    (parity : (K % 3 = 2 ∧ Odd E) ∨ (K % 3 = 1 ∧ Even E)) :
    (∀ k n : ℕ, k = K → n = E →
      let N := k * 2 ^ n + 1
      Nat.iterate (fun x : ZMod N => x * x) (n - 1) ((3 : ZMod N) ^ k) = -1) ↔
    (K * 2 ^ E + 1).Prime := by
  have equiv := criterion proth K E hk hn (size_bound small large) parity
  constructor
  · exact fun h => equiv.mp (h K E rfl rfl)
  · intro h k n kEq nEq
    subst k n
    exact equiv.mpr h

theorem first_iff (proth : H3) : H1 ↔ (90527 * 2 ^ 9162167 + 1 : ℕ).Prime :=
  fixed proth 90527 9162167 (by decide) (by decide)
    (by decide) (by decide)
    (.inl ⟨by decide, Nat.odd_iff.mpr (by decide)⟩)

theorem second_iff (proth : H3) : H2 ↔ (168451 * 2 ^ 19375200 + 1 : ℕ).Prime :=
  fixed proth 168451 19375200 (by decide) (by decide)
    (by decide) (by decide)
    (.inr ⟨by decide, ⟨9687600, by decide⟩⟩)

theorem main : H1 → H2 → H3 → OMA.R_SierpinskiNumber_prime_sierpinski_problem_R1.H2 := by
  intro h₁ h₂ proth k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact ⟨9162167, (first_iff proth).mp h₁⟩
  · exact ⟨19375200, (second_iff proth).mp h₂⟩

end OMA.R_SierpinskiNumber_prime_sierpinski_problem_R1_H2_R2

