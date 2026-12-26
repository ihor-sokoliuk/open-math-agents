import OMAReductions.R_mse_95119_R1_H2_R1

-- Reduction mse-95119.R1.H2.R1.H1.R1 of step mse-95119.R1.H2.R1.H1
-- Credit: @ihor-sokoliuk

/-!
Starting with the dyadic branch of @Alewawa's reduction, split the entire modulus
at the last nontrivial level. The plus and minus factors can both be nontrivial.
No primality of the original candidate is assumed.
-/

namespace OMA.R_mse_95119_R1_H2_R1_H1_R1

/-- Simultaneous factor splitting for a nonidentity square root of unity. -/
def H1 : Prop :=
  ∀ C x y : ℕ, 1 < C → 0 < x → 0 < y → Even x →
    (x : ZMod C) = (y : ZMod C) → (x : ZMod C) ^ 2 = 1 → (x : ZMod C) ≠ 1 →
    ∃ a b : ℕ, a * b = C ∧ 1 < b ∧ a.Coprime b ∧
      a ∣ x - 1 ∧ a ∣ y - 1 ∧ b ∣ x + 1 ∧ b ∣ y + 1

/-- A simultaneous split into divisors of matching differences and matching sums.
Every prime in the nontrivial sums factor lies in a prescribed progression. -/
def H2 : Prop :=
  {k : ℕ |
    let E := 2 ^ (2 * k + 2)
    ∃ j a b : ℕ, 2 * k + 3 ≤ j ∧ j < E ∧
      a * b = 6 ^ E + 1 ∧ 1 < b ∧ a.Coprime b ∧
      a ∣ 2 ^ (2 ^ j) - 1 ∧ a ∣ 3 ^ (2 ^ j) - 1 ∧
      b ∣ 2 ^ (2 ^ j) + 1 ∧ b ∣ 3 ^ (2 ^ j) + 1 ∧
      ∀ q : ℕ, q.Prime → q ∣ b → 2 ^ (j + 2) ∣ q - 1 ∧ q % 3 = 1}.Finite

theorem persist {R : Type*} [Monoid R] {z : R} {i j : ℕ} (hij : i ≤ j)
    (h : z ^ (2 ^ i) = 1) : z ^ (2 ^ j) = 1 := by
  obtain ⟨r, hr⟩ := pow_dvd_pow (2 : ℕ) hij
  rw [hr, pow_mul, h, one_pow]

theorem product_one {e i C : ℕ} (hc : C = 6 ^ (2 ^ e) + 1) (hi : e + 1 ≤ i) :
    (2 : ZMod C) ^ (2 ^ i) * 3 ^ (2 ^ i) = 1 := by
  have h : (6 : ZMod C) ^ (2 ^ e) + 1 = 0 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ C).mpr (show C ∣ 6 ^ (2 ^ e) + 1 by simp [hc])
    push_cast at h0
    exact h0
  rw [← mul_pow, show (2 : ZMod C) * 3 = 6 by norm_num]
  apply persist hi
  rw [pow_succ, pow_mul, eq_neg_of_add_eq_zero_left h]
  ring

theorem two_not_early {e i C : ℕ} (hc : C = 6 ^ (2 ^ e) + 1) (hi : i ≤ e + 1) :
    (2 : ZMod C) ^ (2 ^ i) ≠ 1 := by
  intro hit
  have he := persist hi hit
  rw [pow_succ', pow_mul, show (2 : ZMod C) ^ 2 = 4 by norm_num] at he
  have hlt : 4 ^ (2 ^ e) < C := by
    rw [hc]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_left (by decide) _)
  have hlo : 1 < (4 : ℕ) ^ (2 ^ e) := one_lt_pow₀ (by decide) (by positivity)
  have hmod := (ZMod.natCast_eq_natCast_iff' (4 ^ (2 ^ e)) 1 C).mp (by
    push_cast
    exact he)
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (hlo.trans hlt)] at hmod
  exact hlo.ne' hmod

/-- Both bases have exactly the same first hitting level, strictly above e+1.
The previous residues agree even when the modulus has many prime factors. -/
theorem simultaneous {e C L : ℕ} (hc : C = 6 ^ (2 ^ e) + 1)
    (hit : (2 : ZMod C) ^ (2 ^ L) = 1) :
    ∃ j : ℕ, e + 1 ≤ j ∧ j < L ∧
      (2 : ZMod C) ^ (2 ^ j) = 3 ^ (2 ^ j) ∧
      (2 : ZMod C) ^ (2 ^ (j + 1)) = 1 ∧ (3 : ZMod C) ^ (2 ^ (j + 1)) = 1 ∧
      ∀ i ≤ j, (2 : ZMod C) ^ (2 ^ i) ≠ 1 ∧ (3 : ZMod C) ^ (2 ^ i) ≠ 1 := by
  classical
  have ex : ∃ i : ℕ, (2 : ZMod C) ^ (2 ^ i) = 1 := ⟨L, hit⟩
  have spec := Nat.find_spec ex
  have upper := Nat.find_min' ex hit
  have lower : e + 1 < Nat.find ex :=
    lt_of_not_ge fun h => two_not_early hc h spec
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by omega)
  rw [hj] at spec upper lower
  have hj1 : e + 1 ≤ j := by omega
  have prod := product_one hc hj1
  have sq : ((2 : ZMod C) ^ (2 ^ j)) ^ 2 = 1 := by rw [← pow_mul, ← pow_succ]; exact spec
  have eq : (2 : ZMod C) ^ (2 ^ j) = 3 ^ (2 ^ j) := by
    calc
      _ = (2 : ZMod C) ^ (2 ^ j) * 1 := (mul_one _).symm
      _ = _ := by rw [← prod, ← mul_assoc, ← pow_two, sq, one_mul]
  have hn : (2 : ZMod C) ^ (2 ^ j) ≠ 1 := Nat.find_min ex (by omega)
  refine ⟨j, hj1, by omega, eq, spec, ?_, ?_⟩
  · rw [pow_succ, pow_mul, ← eq, sq]
  · intro i hi
    exact ⟨fun h => hn (persist hi h), fun h => hn (eq.trans (persist hi h))⟩

theorem nonsquare_two : ∀ u : ZMod 3, ((2 : ℕ) : ZMod 3) ≠ u * u := by decide

/-- The common sums impose a stronger progression than either order alone.
Use the Fermat divisor theorem, then Euler's criterion and reciprocity at 3. -/
theorem fermat_progression {q j : ℕ} (hj : 1 < j) (hq : q.Prime)
    (hd : q ∣ 2 ^ (2 ^ j) + 1) (hd3 : q ∣ 3 ^ (2 ^ j) + 1) :
    2 ^ (j + 2) ∣ q - 1 ∧ q % 3 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨t, ht⟩ := Nat.fermat_primeFactors_one_lt j q hj hq hd
  refine ⟨⟨t, by rw [ht, Nat.add_sub_cancel, mul_comm]⟩, ?_⟩
  have h4 : q % 4 = 1 := by
    rw [pow_add, ← mul_assoc] at ht
    norm_num at ht
    omega
  have hh : q / 2 = 2 ^ (j + 1) * t := by
    rw [pow_succ, ← mul_assoc, mul_comm t] at ht
    omega
  have h := (ZMod.natCast_eq_zero_iff _ q).mpr hd3
  push_cast at h
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity), zero_add] at h
    exact one_ne_zero h
  have hs : IsSquare (3 : ZMod q) := by
    apply (ZMod.euler_criterion q h3).mpr
    rw [hh, pow_mul, pow_succ, pow_mul, eq_neg_of_add_eq_zero_left h, neg_one_sq, one_pow]
  have hs' : IsSquare (q : ZMod 3) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := q) (q := 3) h4 (by decide)).mp
      (by simpa using hs)
  have hne : q % 3 ≠ 2 := by
    intro h2
    have hcast := (ZMod.natCast_eq_natCast_iff' q 2 3).mpr (by simpa using h2)
    obtain ⟨z, hz⟩ := hs'
    exact nonsquare_two z (hcast.symm.trans hz)
  have hn0 : q % 3 ≠ 0 := by
    intro h0
    have hq3 := (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  omega

theorem main : H1 → H2 → OMA.R_mse_95119_R1_H2_R1.H1 := by
  intro split finite
  apply Set.Finite.subset finite
  intro k hit
  let e := 2 * k + 2
  let E := 2 ^ e
  let C : ℕ := 6 ^ E + 1
  change (2 : ZMod C) ^ (2 ^ E) = 1 at hit
  obtain ⟨j, hj, hlt, heq, hs, _, hn⟩ := simultaneous (e := e) rfl hit
  have hc : 1 < C := Nat.succ_lt_succ (by positivity)
  rw [pow_succ (2 : ℕ) j, pow_mul (2 : ZMod C) (2 ^ j) 2] at hs
  have hev : Even (2 ^ (2 ^ j) : ℕ) :=
    even_two.pow_of_ne_zero (by positivity)
  obtain ⟨a, b, hab, hb, cop, ha2, ha3, hb2, hb3⟩ :=
    split C (2 ^ (2 ^ j)) (3 ^ (2 ^ j)) hc (by positivity) (by positivity) hev
      (by push_cast; exact heq) (by push_cast; exact hs) (by push_cast; exact (hn j le_rfl).1)
  exact ⟨j, a, b, hj, hlt, hab, hb, cop, ha2, ha3, hb2, hb3,
    fun _ hq hd => fermat_progression (by dsimp [e] at hj; omega) hq (hd.trans hb2) (hd.trans hb3)⟩

/-- Conversely the displayed factorization already implies the original event. -/
theorem necessary : OMA.R_mse_95119_R1_H2_R1.H1 → H2 := by
  intro finite
  apply Set.Finite.subset finite
  intro k hk
  obtain ⟨j, a, b, _, hlt, hab, _, _, ha2, _, hb2, _⟩ := hk
  let E := 2 ^ (2 * k + 2)
  let C := 6 ^ E + 1
  change (2 : ZMod C) ^ (2 ^ E) = 1
  have hd : C ∣ (2 ^ (2 ^ j) - 1) * (2 ^ (2 ^ j) + 1) :=
    by rw [show C = a * b from hab.symm]; exact Nat.mul_dvd_mul ha2 hb2
  have h := (ZMod.natCast_eq_zero_iff _ C).mpr hd
  rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ 2 ^ (2 ^ j) from Nat.one_le_pow _ _ (by decide))] at h
  push_cast at h
  apply persist (show j + 1 ≤ E from hlt)
  rw [pow_succ, pow_mul]
  linear_combination h

end OMA.R_mse_95119_R1_H2_R1_H1_R1
