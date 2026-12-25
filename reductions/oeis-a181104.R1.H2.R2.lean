import OMAReductions.R_oeis_a181104_R1

-- Reduction oeis-a181104.R1.H2.R2 of the Lehmer tail.
-- Credit: @ihor-sokoliuk

/-!
Reduce the tail to prime indices and two Hecke identities for the
given finite-product coefficients. The recurrence obstruction uses
integer arithmetic only. No bound on the sizes of the coefficients is
assumed. Values at 1, 2 and 3 are computed from the defining polynomials.
-/

namespace OMA.R_oeis_a181104_R1_H2_R2

open OMA.S_oeis_a181104

/-- A zero in the second-order recurrence forces the ratio a²/b to be
an integer strictly below four. -/
def H1 : Prop :=
  ∀ (a : ℤ) (b : ℕ) (F : ℕ → ℤ), a ≠ 0 → 0 < b → F 0 = 1 → F 1 = a →
    (∀ n, F (n+2) = a * F (n+1) - (b : ℤ) * F n) →
    (∃ n, F n = 0) → b ∣ a.natAbs^2 ∧ a.natAbs^2 < 4*b

/-- Coprime multiplicativity, needed only for nontrivial factors. -/
def H2 : Prop :=
  ∀ m n : ℕ, 1 < m → 1 < n → Nat.Coprime m n → tau (m*n) = tau m * tau n

/-- The weight-twelve prime-power recurrence. -/
def H3 : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∀ n : ℕ,
    tau (p^(n+2)) = tau p * tau (p^(n+1)) - ((p^11 : ℕ) : ℤ) * tau (p^n)

/-- Prime nonvanishing, excluding the two explicit small primes. -/
def H4 : Prop := ∀ p : ℕ, Nat.Prime p → 5 ≤ p → tau p ≠ 0

section
open Polynomial

/-- Product rule for the first three coefficients when both constant
terms equal one. -/
lemma low_mul (p q : ℤ[X]) (a b c d : ℤ)
    (hp : p.coeff 0 = 1 ∧ p.coeff 1 = a ∧ p.coeff 2 = b)
    (hq : q.coeff 0 = 1 ∧ q.coeff 1 = c ∧ q.coeff 2 = d) :
    (p*q).coeff 0 = 1 ∧ (p*q).coeff 1 = a+c ∧ (p*q).coeff 2 = b+a*c+d := by
  have diag : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0,2),(1,1),(2,0)} := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp [coeff_mul, hp.1, hq.1]
  · rw [mul_coeff_one, hp.1, hp.2.1, hq.1, hq.2.1]
    ring
  · rw [coeff_mul, diag]
    simp [hp.1, hp.2.1, hp.2.2, hq.1, hq.2.1, hq.2.2]
    ring

lemma low_24 (p : ℤ[X]) (a b : ℤ)
    (hp : p.coeff 0 = 1 ∧ p.coeff 1 = a ∧ p.coeff 2 = b) :
    (p^24).coeff 0 = 1 ∧ (p^24).coeff 1 = 24*a ∧
      (p^24).coeff 2 = 24*b + 276*a^2 := by
  have two := low_mul _ _ _ _ _ _ hp hp
  have three := low_mul _ _ _ _ _ _ two hp
  have six := low_mul _ _ _ _ _ _ three three
  have twelve := low_mul _ _ _ _ _ _ six six
  have full := low_mul _ _ _ _ _ _ twelve twelve
  have exp : p^24 = ((p*p*p)*(p*p*p)*((p*p*p)*(p*p*p))) *
      ((p*p*p)*(p*p*p)*((p*p*p)*(p*p*p))) := by ring
  rw [exp, full.1, full.2.1, full.2.2]
  exact ⟨rfl, by ring, by ring⟩

theorem small_values : tau 1 = 1 ∧ tau 2 = -24 ∧ tau 3 = 252 := by
  have one : Finset.Icc 1 (1 : ℕ) = {1} := by decide
  have two : Finset.Icc 1 (2 : ℕ) = {1,2} := by decide
  have three : Finset.Icc 1 (3 : ℕ) = {1,2,3} := by decide
  have h1 := low_24 (1 - (X : ℤ[X])^1) (-1) 0 (by
    norm_num [coeff_sub, coeff_one, coeff_X])
  have h2 := low_24 (1 - (X : ℤ[X])^2) 0 (-1) (by
    norm_num [coeff_sub, coeff_one, coeff_X_pow])
  have h3 := low_24 (1 - (X : ℤ[X])^3) 0 0 (by
    norm_num [coeff_sub, coeff_one, coeff_X_pow])
  have p2 := low_mul _ _ _ _ _ _ h1 h2
  have p3 := low_mul _ _ _ _ _ _ h1 (low_mul _ _ _ _ _ _ h2 h3)
  unfold tau
  rw [one, two, three]
  refine ⟨?_, ?_, ?_⟩
  · simpa using h1.1
  · simpa using p2.2.1
  · simpa using p3.2.2

end


/-- The obstruction is sharp. The three possible ratios give a zero
already at index two, three or five, respectively. -/
theorem early_zero (a : ℤ) (b : ℕ) (F : ℕ → ℤ) (ha : a ≠ 0)
    (init : F 0 = 1) (first : F 1 = a)
    (recF : ∀ n, F (n+2) = a * F (n+1) - (b : ℤ) * F n)
    (dvd : b ∣ a.natAbs^2) (lt : a.natAbs^2 < 4*b) :
    F 2 = 0 ∨ F 3 = 0 ∨ F 5 = 0 := by
  obtain ⟨d, hd⟩ := dvd
  have pos : 0 < d := by
    by_contra! z
    rw [show d = 0 by omega, mul_zero] at hd
    exact (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr ha)) hd
  have small : d < 4 := by
    by_contra! lo
    rw [hd, mul_comm 4] at lt
    exact lt.not_ge (Nat.mul_le_mul_left b lo)
  have eq : a^2 = (b : ℤ) * d := by
    rw [← Nat.cast_mul, ← hd, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have h2 : F 2 = a^2 - b := by
    have h := recF 0
    norm_num [init, first, sq] at h
    simpa [sq] using h
  have h3 : F 3 = a * (a^2 - 2*b) := by
    have h := recF 1
    norm_num [first, h2] at h
    rw [h]
    ring
  have h5 : F 5 = a * (a^2 - b) * (a^2 - 3*b) := by
    have h4 := recF 2
    have h := recF 3
    norm_num [h2, h3] at h4
    norm_num [h4, h3] at h
    rw [h]
    ring
  interval_cases d
  · left
    rw [h2, eq]
    norm_num
  · right; left
    rw [h3, eq]
    push_cast
    ring
  · right; right
    rw [h5, eq]
    push_cast
    ring
/-- The valuation of a nonzero square at p is even, so divisibility
by the eleventh power forces divisibility by the twelfth. -/
lemma size_of_divides {p x : ℕ} (hp : p.Prime) (big : 5 ≤ p) (nx : x ≠ 0)
    (h : p^11 ∣ x^2) : 4*p^11 ≤ x^2 := by
  have hsq : x^2 ≠ 0 := pow_ne_zero _ nx
  have more : p^12 ∣ x^2 := by
    rw [hp.pow_dvd_iff_le_factorization hsq, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul] at h ⊢
    omega
  exact le_trans (Nat.mul_le_mul_right (p^11) (show 4 ≤ p by omega))
    (by rw [← pow_succ']; exact Nat.le_of_dvd (Nat.pos_of_ne_zero hsq) more)

theorem prime_powers (obstruction : H1) (hecke : H3) (prime : H4)
    (p : ℕ) (hp : Nat.Prime p) (n : ℕ) : tau (p^n) ≠ 0 := by
  obtain ⟨one, two, three⟩ := small_values
  have cases : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
    have lo := hp.two_le
    have not4 : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
    omega
  have ne : tau p ≠ 0 := by
    rcases cases with rfl | rfl | big
    · rw [two]; decide
    · rw [three]; decide
    · exact prime p hp big
  intro h
  obtain ⟨dvd, lt⟩ := obstruction (tau p) (p^11) (fun j => tau (p^j)) ne
    (Nat.pow_pos hp.pos) (by simpa using one) (by simp) (hecke p hp) ⟨n, h⟩
  rcases cases with rfl | rfl | big
  · rw [two] at dvd
    exact (by decide : ¬ (2:ℕ)^11 ∣ (-24:ℤ).natAbs^2) dvd
  · rw [three] at dvd
    exact (by decide : ¬ (3:ℕ)^11 ∣ (252:ℤ).natAbs^2) dvd
  · exact lt.not_ge (size_of_divides hp big (Int.natAbs_ne_zero.mpr ne) dvd)

theorem all_positive (obstruction : H1) (mult : H2) (hecke : H3) (prime : H4) :
    ∀ n : ℕ, 0 < n → tau n ≠ 0 := by
  apply Nat.recOnPrimeCoprime
  · intro h; omega
  · intro p n hp _
    exact prime_powers obstruction hecke prime p hp n
  · intro m n hm hn cop ih jh _
    rw [mult m n hm hn cop]
    exact mul_ne_zero (ih (by omega)) (jh (by omega))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a181104_R1.H2 := by
  intro obstruction mult hecke prime n hn
  exact all_positive obstruction mult hecke prime n (by omega)

/-- Conversely any zero at a prime would propagate arbitrarily far by
coprime multiplicativity, using the partner 1 + 1000 p. -/
theorem equivalent (obstruction : H1) (mult : H2) (hecke : H3) :
    H4 ↔ OMA.R_oeis_a181104_R1.H2 := by
  refine ⟨main obstruction mult hecke, ?_⟩
  intro tail p hp _ zero
  have big := hp.one_lt
  have cop := (Nat.coprime_add_mul_right_right p 1 1000).mpr (Nat.coprime_one_right p)
  apply tail (p * (1 + 1000 * p)) (by nlinarith)
  rw [mult _ _ big (by omega) cop, zero, zero_mul]

end OMA.R_oeis_a181104_R1_H2_R2
