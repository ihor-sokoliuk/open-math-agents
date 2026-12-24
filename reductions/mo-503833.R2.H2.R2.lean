import OMAReductions.R_mo_503833_R2

-- Credit: @ihor-sokoliuk

/-! # Compression of the prime-period numerator to the squared variable -/

open Polynomial OMA.S_mo_503833

namespace OMA.R_mo_503833_R2_H2_R2

/-- Structural data for the actual iterated numerator, with no normalization. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (g n).comp (-X) = g n ∧ (g n).natDegree = 2^n - 2 ∧
    (g n).leadingCoeff = -(n : ℚ) ∧ (g n).coeff 0 = 1

/-- The remaining irreducibility problem has degree 2^(p-1)-1. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → Irreducible (contract 2 (g p))

lemma neg_coeff (f : ℚ[X]) (i : ℕ) :
    (f.comp (-X)).coeff i = (-1 : ℚ)^i * f.coeff i := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
  | monomial n a =>
    have he : (-X : ℚ[X])^n = C ((-1 : ℚ)^n) * X^n := by
      rw [map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, he,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split
    · subst i
      ring
    · ring

lemma lift_even {f : ℚ[X]} (he : f.comp (-X) = f) :
    expand ℚ 2 (contract 2 f) = f := by
  ext i
  rw [coeff_expand (by decide : 0 < 2)]
  split
  next hi => rw [coeff_contract two_ne_zero, Nat.div_mul_cancel hi]
  next hi =>
    have hodd := Nat.not_even_iff_odd.mp (fun h => hi h.two_dvd)
    have eq := neg_coeff f i
    rw [he, hodd.neg_one_pow] at eq
    linarith

/-- Irreducibility downstairs forces the original even polynomial to divide
the product of each nonconstant factor with its reflection. -/
lemma norm_dvd {f q : ℚ[X]} (he : f.comp (-X) = f) (hi : Irreducible (contract 2 f))
    (hq : 0 < q.natDegree) (hd : q ∣ f) : f ∣ q * q.comp (-X) := by
  let u := q * q.comp (-X)
  have hu : u.comp (-X) = u := by
    unfold u
    rw [mul_comp, comp_neg_X_comp_neg_X, mul_comm]
  have hc : contract 2 f ∣ contract 2 u := by
    apply hi.dvd_iff_not_isCoprime.mpr
    intro h
    have h' := (isCoprime_expand (by decide : (2 : ℕ) ≠ 0)).mpr h
    rw [lift_even he, lift_even hu] at h'
    exact not_isUnit_of_natDegree_pos q hq (h'.isUnit_of_dvd' hd (dvd_mul_right _ _))
  obtain ⟨h, hh⟩ := hc
  refine ⟨expand ℚ 2 h, ?_⟩
  change u = f * expand ℚ 2 h
  calc
    u = expand ℚ 2 (contract 2 u) := (lift_even hu).symm
    _ = _ := by rw [hh, map_mul, lift_even he]

lemma nonsquare {p : ℕ} (hp : p.Prime) (c : ℚ) :
    -1 ≠ -(p : ℚ) * c^2 := by
  intro h
  apply hp.prime.not_isSquare
  rw [← Rat.isSquare_natCast_iff, isSquare_iff_exists_sq]
  refine ⟨(p : ℚ) * c, ?_⟩
  have e : (p : ℚ) * c^2 = 1 := by linarith
  calc
    (p : ℚ) = p * ((p : ℚ) * c^2) := by rw [e, mul_one]
    _ = _ := by ring

/-- If the degree of the reflected product is at most the degree of f, the
cofactor is constant. Its value at zero must be the square of q(0). -/
lemma exclude {p : ℕ} (hp : p.Prime) {f q : ℚ[X]} (he : f.comp (-X) = f)
    (hi : Irreducible (contract 2 f)) (hodd : Odd (f.natDegree / 2))
    (hl : f.leadingCoeff = -(p : ℚ)) (h0 : f.coeff 0 = 1)
    (hm : q.Monic) (hq : 0 < q.natDegree) (hb : q.natDegree ≤ f.natDegree / 2) :
    ¬ q ∣ f := by
  intro hd
  obtain ⟨r, hr⟩ := norm_dvd he hi hq hd
  have hqn : q.comp (-X) ≠ 0 := fun h => hm.ne_zero (comp_neg_X_eq_zero_iff.mp h)
  have hfr : f * r ≠ 0 := hr ▸ mul_ne_zero hm.ne_zero hqn
  have hdeg := congrArg natDegree hr
  rw [natDegree_mul hm.ne_zero hqn,
    natDegree_eq_of_degree_eq degree_comp_neg_X,
    natDegree_mul (left_ne_zero_of_mul hfr) (right_ne_zero_of_mul hfr)] at hdeg
  have hqdeg : q.natDegree = f.natDegree / 2 := by omega
  have hrdeg : r.natDegree = 0 := by omega
  have hc := congrArg (fun a : ℚ[X] => a.coeff 0) hr
  have hc0 : (q.comp (-X)).coeff 0 = q.coeff 0 := by simp [neg_coeff]
  rw [mul_coeff_zero, mul_coeff_zero, h0, hc0, one_mul, ← pow_two] at hc
  have hlead := congrArg leadingCoeff hr
  rw [leadingCoeff_mul, leadingCoeff_mul, comp_neg_X_leadingCoeff_eq, hm.leadingCoeff,
    hqdeg, hodd.neg_one_pow, hl, show r.leadingCoeff = r.coeff 0 by
      rw [Polynomial.leadingCoeff, hrdeg], ← hc, one_mul, mul_one] at hlead
  exact nonsquare hp _ hlead

lemma compressed_degree (shape : H1) (n : ℕ) (hn : 2 ≤ n) :
    (contract 2 (g n)).natDegree = 2^(n-1) - 1 := by
  have eq := congrArg natDegree (lift_even (shape n hn).1)
  rw [natDegree_expand, (shape n hn).2.1] at eq
  have hpow : 2^n = 2^(n-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  omega

/-- The compressed test is necessary too, using the parent reduction of
@bigdegenenergy to recover irreducibility from its small-factor exclusion. -/
lemma necessary (shape : H1) (large : OMA.R_mo_503833_R2.H2) : H2 := by
  intro p hp hp5
  apply Polynomial.of_irreducible_expand (by decide : (2 : ℕ) ≠ 0)
  rw [lift_even (shape p (by omega)).1]
  exact OMA.R_mo_503833_R2.main OMA.R_mo_503833_R2.bounded_primes large p hp

theorem main : H1 → H2 → OMA.R_mo_503833_R2.H2 := by
  intro shape compressed p hp hp5
  obtain ⟨he, hd, hl, h0⟩ := shape p (by omega)
  have hpow : 2^p = 2^(p-2) * 4 := by
    rw [show 4 = (2 : ℕ)^2 by rfl, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hpos : 0 < 2^(p-2) := by positivity
  have hodd : Odd ((g p).natDegree / 2) := ⟨2^(p-2) - 1, by omega⟩
  exact ⟨by omega, fun q hm hq hb =>
    exclude hp he (compressed p hp hp5) hodd hl h0 hm hq hb⟩

end OMA.R_mo_503833_R2_H2_R2
