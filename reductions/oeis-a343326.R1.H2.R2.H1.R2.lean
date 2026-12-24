import OMAReductions.R_oeis_a343326_R1_H2_R2

-- Credit: @ihor-sokoliuk

/-! # A bounded three-variable criterion for the prime branch of A343326 -/

open Finset

namespace OMA.R_oeis_a343326_R1_H2_R2_H1_R2

/-- The pair parities choose a unique right side before either difference is known. -/
def H1 : Prop :=
  ∀ n A C u v : ℕ, u%2 = A%2 → v%2 = C%2 →
    ((3*A^3 + C^3 + 9*A*u^2 + 3*C*v^2 = 24*n + 4*(C%3) ∨
      3*A^3 + C^3 + 9*A*u^2 + 3*C*v^2 = 24*n + 4*(C%3) + 12) ↔
      3*A^3 + C^3 + 9*A*u^2 + 3*C*v^2 = 24*n + 4*(C%3) + 12*((A + C/3)%2))

/-- Search only bounded pair sums and the half-index of one difference.
The remaining difference is recovered uniquely by a square-root test. -/
def H2 : Prop :=
  ∀ n : ℕ, 400 < n → n.Prime →
    ∃ A ∈ Icc 1 (Nat.nthRoot 3 (8*n + 6)),
    ∃ C ∈ Icc 1 (Nat.nthRoot 3 (24*n + 20 - 3*A^3)),
      let T := 24*n + 4*(C%3) + 12*((A + C/3)%2)
      let L := 3*A^3 + C^3
      C ≠ 3*A ∧ T ≤ 4*L ∧
      (T%9 = L%9 ∨ T%9 = (L + 3*C)%9) ∧
      (T = 24*n → Nat.gcd A C ∣ 8) ∧
      ∃ i ∈ range (A/2 + 1),
        let u := A%2 + 2*i
        let D := L + 9*A*u^2
        let Q := (T - D) / (3*C)
        D ≤ T ∧ 3*C ∣ T - D ∧ Q.sqrt^2 = Q ∧ Q.sqrt ≤ C ∧ Q.sqrt%2 = C%2

lemma ninths (L C v : ℕ) :
    (L + 3*C*v^2)%9 = L%9 ∨ (L + 3*C*v^2)%9 = (L + 3*C)%9 := by
  have h : v^2 % 3 = 0 ∨ v^2 % 3 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt v (by decide : 0 < 3)
    interval_cases v%3 <;> decide
  have hq := Nat.mod_add_div (v^2) 3
  rcases h with h | h
  · left
    have e : L + 3*C*v^2 = L + 9*(C*(v^2/3)) := by
      conv_lhs => rw [show v^2 = 3*(v^2/3) by omega]
      ring
    rw [e, Nat.add_mul_mod_self_left]
  · right
    have e : L + 3*C*v^2 = L + 3*C + 9*(C*(v^2/3)) := by
      conv_lhs => rw [show v^2 = 1 + 3*(v^2/3) by omega]
      ring
    rw [e, Nat.add_mul_mod_self_left]

/-- At the exact multiple 24n, C is divisible by 3. After division by 3
every term is a multiple of gcd(A,C), which cannot contain the prime n. -/
lemma exact_gcd {n A C u v : ℕ} (hp : n.Prime) (ha : 0 < A) (hlt : A < n)
    (hC : 3 ∣ C) (he : 3*A^3 + C^3 + 9*A*u^2 + 3*C*v^2 = 24*n) :
    Nat.gcd A C ∣ 8 := by
  have ht : Nat.gcd A C ∣ 8*n := by
    obtain ⟨c, rfl⟩ := hC
    have eq : 8*n = A * (A^2 + 3*u^2) + (3*c) * (3*c^2 + v^2) := by
      linarith
    rw [eq]
    exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  have cop : n.Coprime (Nat.gcd A C) := hp.coprime_iff_not_dvd.mpr fun hd =>
    (not_le.mpr hlt) (Nat.le_of_dvd ha (hd.trans (Nat.gcd_dvd_left _ _)))
  exact cop.symm.dvd_of_dvd_mul_right ht

/-- An exact test, with no spurious solution if subtraction would truncate. -/
lemma square_test {D T C : ℕ} (hc : 0 < C) :
    (∃ v : ℕ, v ≤ C ∧ v%2 = C%2 ∧ D + 3*C*v^2 = T) ↔
      let Q := (T - D) / (3*C)
      D ≤ T ∧ 3*C ∣ T - D ∧ Q.sqrt^2 = Q ∧ Q.sqrt ≤ C ∧ Q.sqrt%2 = C%2 := by
  have pos : 0 < 3*C := by omega
  constructor
  · rintro ⟨v, hv, hpar, he⟩
    have hD : T - D = 3*C*v^2 := by omega
    have hQ : (T - D) / (3*C) = v^2 := by rw [hD, Nat.mul_div_cancel_left _ pos]
    dsimp only
    rw [hQ, Nat.sqrt_eq']
    exact ⟨by omega, by rw [hD]; exact dvd_mul_right _ _, rfl, hv, hpar⟩
  · rintro ⟨hDT, hd, hs, hv, hpar⟩
    refine ⟨_, hv, hpar, ?_⟩
    rw [hs, Nat.mul_div_cancel' hd, Nat.add_sub_of_le hDT]

lemma box_bounds {n A C u v T : ℕ} (hn : 400 < n) (hc : 0 < C)
    (hu : u ≤ A) (hv : v ≤ C) (ht : T ≤ 24*n + 20) (he : 3*A^3 + C^3 + 9*A*u^2 + 3*C*v^2 = T) :
    A ≤ Nat.nthRoot 3 (8*n + 6) ∧ C ≤ Nat.nthRoot 3 (24*n + 20 - 3*A^3) ∧
      T ≤ 4*(3*A^3 + C^3) ∧ A < n := by
  have hC : 0 < C^3 := by positivity
  have hA : A^3 ≤ 8*n + 6 := by omega
  refine ⟨(Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr hA,
    (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (by omega), ?_, ?_⟩
  · have h₁ := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hu 2)
    have h₂ := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hv 2)
    linarith
  · by_contra! h
    have hlt : 8*n + 6 < n^3 := by
      have hs : 9 ≤ n^2 := by nlinarith
      nlinarith [Nat.mul_le_mul_left n hs]
    exact hlt.not_ge ((Nat.pow_le_pow_left h 3).trans hA)

lemma necessary (parity : H1) (tail : OMA.R_oeis_a343326_R1_H2_R2.H1) : H2 := by
  intro n hn hp
  obtain ⟨A, C, u, v, hne, ha, hc, hu, hv, hpu, hpv, hits⟩ := tail n hn hp
  let T := 24*n + 4*(C%3) + 12*((A + C/3)%2)
  let L := 3*A^3 + C^3
  have he : L + 9*A*u^2 + 3*C*v^2 = T := (parity n A C u v hpu hpv).mp hits
  have ht : T ≤ 24*n + 20 := by unfold T; omega
  obtain ⟨hA, hC, shell, hlt⟩ := box_bounds hn hc hu hv ht he
  refine ⟨A, mem_Icc.mpr ⟨ha, hA⟩, C, mem_Icc.mpr ⟨hc, hC⟩, hne, shell, ?_, ?_, ?_⟩
  · change T%9 = L%9 ∨ T%9 = (L + 3*C)%9
    rw [← he, show L + 9*A*u^2 + 3*C*v^2 = L + 3*C*v^2 + 9*(A*u^2) by ring,
      Nat.add_mul_mod_self_left]
    exact ninths L C v
  · intro h
    have h3 : 3 ∣ C := Nat.dvd_of_mod_eq_zero (by omega)
    exact exact_gcd hp ha hlt h3 (he.trans h)
  · refine ⟨u / 2, mem_range.mpr (by omega), ?_⟩
    dsimp only
    rw [show A%2 + 2*(u/2) = u by omega]
    exact (square_test hc).mp ⟨v, hv, hpv, he⟩

theorem main : H1 → H2 → OMA.R_oeis_a343326_R1_H2_R2.H1 := by
  intro parity search n hn hp
  obtain ⟨A, hA, C, hC, hne, _, _, _, i, hi, info⟩ := search n hn hp
  have ha := (mem_Icc.mp hA).1
  have hc := (mem_Icc.mp hC).1
  have hi' := mem_range.mp hi
  let u := A%2 + 2*i
  have hu : u ≤ A := by unfold u; omega
  have hpu : u%2 = A%2 := by unfold u; omega
  let T := 24*n + 4*(C%3) + 12*((A + C/3)%2)
  obtain ⟨v, hv, hpv, he⟩ :=
    (square_test (D := 3*A^3 + C^3 + 9*A*u^2) (T := T) hc).mpr info
  exact ⟨A, C, u, v, hne, ha, hc, hu, hv, hpu, hpv, (parity n A C u v hpu hpv).mpr he⟩

end OMA.R_oeis_a343326_R1_H2_R2_H1_R2
