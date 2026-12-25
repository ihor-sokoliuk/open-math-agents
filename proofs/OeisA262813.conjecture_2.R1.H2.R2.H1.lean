import OMAReductions.R_OeisA262813_conjecture_2_R1_H2_R2

-- Credit: @ihor-sokoliuk

/-! # Reflections of the integral form u² + 8y²

For p² = a² + 8c², reflect (u,v) to ((au+8cv)/p,(cu-av)/p).
The parity of the square coordinate changes, so no fixed point can
survive taking absolute values. The only obstruction is the excluded
triangular index zero, which gives a first coordinate of ±1. -/

namespace OMA.TriangularReflection

/-- This signature in natural numbers is also indexed under
OMA.R_oeis_a256544_conjecture_R1_H1_R1.eight_tri_add_one. -/
lemma tri (z : ℕ) : (2*(z : ℤ)+1)^2 = 8*(Nat.triangular z : ℤ)+1 := by
  have h : 2 * Nat.triangular z = z * (z + 1) := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one z)
  have hi : 2 * (Nat.triangular z : ℤ) = z * ((z : ℤ)+1) := by exact_mod_cast h
  linarith

lemma odd_mul {p : ℤ} (hp : p % 2 = 1) (x : ℤ) : (p*x) % 2 = x % 2 := by
  rw [Int.mul_emod, hp, one_mul, Int.emod_emod]

lemma norm {a c p u v U Y : ℤ} (hp : 0 < p) (h : a^2 + 8*c^2 = p^2)
    (hU : a*u + 8*c*v = p*U) (hY : c*u - a*v = p*Y) :
    U^2 + 8*Y^2 = u^2 + 8*v^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
  calc
    p^2 * (U^2 + 8*Y^2) = (p*U)^2 + 8*(p*Y)^2 := by ring
    _ = (a^2 + 8*c^2) * (u^2+8*v^2) := by rw [← hU, ← hY]; ring
    _ = _ := by rw [h]

lemma change_parity {a c p u v U Y : ℤ} (hp : p % 2 = 1)
    (ha : a % 2 = 1) (hc : c % 2 = 1) (hu : u % 2 = 1)
    (hU : a*u + 8*c*v = p*U) (hY : c*u - a*v = p*Y) :
    U % 2 = 1 ∧ Y.natAbs ≠ v.natAbs := by
  have e := congrArg (fun x : ℤ => x % 2) hU
  have f := congrArg (fun x : ℤ => x % 2) (sub_eq_iff_eq_add.mp hY)
  have g : (8*c*v) % 2 = 0 := by rw [mul_assoc]; omega
  change (a*u + 8*c*v) % 2 = (p*U) % 2 at e
  change (c*u) % 2 = (p*Y + a*v) % 2 at f
  rw [Int.add_emod, odd_mul ha, g, odd_mul hp] at e
  rw [Int.add_emod, odd_mul hc, odd_mul hp, odd_mul ha] at f
  omega

/-- A signed norm representation with the opposite square parity gives
a second valid pair unless the first coordinate has absolute value one. -/
lemma boundary {y z : ℕ} {U Y : ℤ}
    (uniq : ∀ Y Z : ℕ, 0 < Z → Y^2 + Nat.triangular Z = y^2 + Nat.triangular z → Y = y)
    (h : U^2 + 8*Y^2 = (2*(z : ℤ)+1)^2 + 8*(y : ℤ)^2)
    (hu : U % 2 = 1) (hy : Y.natAbs ≠ y) :
    (U = 1 ∨ U = -1) ∧ ∃ t : ℕ, y^2 + Nat.triangular z = t^2 := by
  let Z := U.natAbs / 2
  have hz : 2 * (Z : ℤ) + 1 = (U.natAbs : ℤ) := by unfold Z; omega
  have hu' : (2 * (Z : ℤ) + 1)^2 = U^2 := by rw [hz]; simp
  have hy' : (Y.natAbs : ℤ)^2 = Y^2 := by simp
  have eq : Y.natAbs^2 + Nat.triangular Z = y^2 + Nat.triangular z := by
    have ei : (Y.natAbs : ℤ)^2 + (Nat.triangular Z : ℤ) =
        (y : ℤ)^2 + (Nat.triangular z : ℤ) := by
      linarith [tri Z, tri z]
    exact_mod_cast ei
  have zero : Z = 0 := by
    by_contra hZ
    exact hy (uniq _ _ (Nat.pos_of_ne_zero hZ) eq)
  exact ⟨by omega, Y.natAbs, by simpa [zero] using eq.symm⟩

lemma second_dvd {a c p u v : ℤ} (hp : Prime p) (hop : p % 2 = 1)
    (hc : 0 < c) (hcp : c < p) (he : a^2 + 8*c^2 = p^2)
    (h : p ∣ a*u + 8*c*v) : p ∣ c*u - a*v := by
  have h2 : ¬ p ∣ 2 := fun hd => by
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hd
    omega
  have h8 : ¬ p ∣ 8 := fun hd => h2 (hp.dvd_of_dvd_pow (show p ∣ (2 : ℤ)^3 from hd))
  have hnc : ¬ p ∣ c := fun hd => (not_le.mpr hcp) (Int.le_of_dvd hc hd)
  have prod : p ∣ (8*c) * (c*u - a*v) := by
    rw [show 8*c*(c*u-a*v) = p*(p*u) - a*(a*u+8*c*v) by
      linear_combination u * he]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right h _)
  exact (hp.dvd_or_dvd prod).resolve_left (fun hd => (hp.dvd_or_dvd hd).elim h8 hnc)

lemma reflection {y z : ℕ} {p a c v : ℤ}
    (uniq : ∀ Y Z : ℕ, 0 < Z → Y^2 + Nat.triangular Z = y^2 + Nat.triangular z → Y = y)
    (hp : Prime p) (hc : 0 < c) (hcp : c < p)
    (op : p % 2 = 1) (oa : a % 2 = 1) (oc : c % 2 = 1)
    (he : a^2 + 8*c^2 = p^2) (hv : v.natAbs = y)
    (hd : p ∣ a*(2*(z : ℤ)+1) + 8*c*v) :
    (a*(2*(z : ℤ)+1) + 8*c*v = p ∨ a*(2*(z : ℤ)+1) + 8*c*v = -p) ∧
    (∃ t : ℕ, y^2 + Nat.triangular z = t^2) := by
  obtain ⟨Y, hY⟩ := second_dvd hp op hc hcp he hd
  obtain ⟨U, hU⟩ := hd
  have h := norm (hc.trans hcp) he hU hY
  have hv' : v^2 = (y : ℤ)^2 := Int.natAbs_eq_iff_sq_eq.mp (by simpa using hv)
  rw [hv'] at h
  obtain ⟨hu, hy⟩ := change_parity op oa oc (by omega) hU hY
  rw [hv] at hy
  obtain ⟨hbound, hs⟩ := boundary uniq h hu hy
  refine ⟨?_, hs⟩
  rcases hbound with rfl | rfl <;> simp [hU]

/-- The plus choice can only land on the boundary in a degenerate case. -/
lemma plus_boundary {u y p a c : ℤ} (hu : 3 ≤ u) (hy : 0 ≤ y)
    (hp : Prime p) (ha : 0 < a) (hap : a < p) (hc : 0 < c)
    (he : a^2 + 8*c^2 = p^2)
    (h : a*u + 8*c*y = p ∨ a*u + 8*c*y = -p) :
    y = 0 ∧ a = 1 ∧ u = p := by
  have hp0 := ha.trans hap
  have h₁ : 3*a ≤ a*u := by nlinarith
  have h₂ : 0 ≤ 8*c*y := by positivity
  have eq : a*u + 8*c*y = p := h.resolve_right (by omega)
  have zero : y = 0 := by
    by_contra hy'
    have hy1 : 1 ≤ y := by omega
    have h₃ : 8*c ≤ 8*c*y := by nlinarith
    have h₄ : 3*a + 8*c ≤ p := by omega
    have h₅ := pow_le_pow_left₀ (by positivity : 0 ≤ 3*a+8*c) h₄ 2
    nlinarith [mul_pos ha hc]
  rw [zero, mul_zero, add_zero] at eq
  have hau : p ∣ a*u := by rw [eq]
  have hpu := (hp.dvd_or_dvd hau).resolve_left
    (fun hd => (not_le.mpr hap) (Int.le_of_dvd ha hd))
  have hle := Int.le_of_dvd (by omega : 0 < u) hpu
  have h₆ : 1 ≤ a := by omega
  have h₇ : 0 < u := by omega
  have h₈ : u ≤ a*u := by nlinarith
  have hup : u = p := by omega
  exact ⟨zero, mul_right_cancel₀ h₇.ne' (by rw [one_mul, eq, hup]), hup⟩

lemma product {a c p : ℤ} (he : a^2 + 8*c^2 = p^2) (u y : ℤ) :
    (a*u + 8*c*y)*(a*u - 8*c*y) = p^2*u^2 - 8*c^2*(u^2 + 8*y^2) := by
  rw [← he]
  ring

end OMA.TriangularReflection

open OMA.TriangularReflection

theorem OMA.solution : OMA.R_OeisA262813_conjecture_2_R1_H2_R2.H1 := by
  intro y z hz uniq
  dsimp only
  intro p a c hp ha hap hc hcp op oa oc he hd
  let u := 2*(z : ℤ)+1
  have hu : 3 ≤ u := by unfold u; omega
  have plus (h : p ∣ a*u + 8*c*y) :
      (y : ℤ) = 0 ∧ a = 1 ∧ u = p := by
    have hb := (reflection (v := (y : ℤ)) uniq hp hc hcp op oa oc he (by simp) h).1
    exact plus_boundary hu (by positivity) hp ha hap hc he hb
  have hprod : p ∣ (a*u + 8*c*y)*(a*u - 8*c*y) := by
    rw [product he]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
      (dvd_mul_of_dvd_right hd _)
  have hminus : p ∣ a*u - 8*c*y := by
    rcases hp.dvd_or_dvd hprod with h | h
    · obtain ⟨h0, _, _⟩ := plus h
      simpa [h0] using h
    · exact h
  have hneg : p ∣ a*u + 8*c*(-(y : ℤ)) := by simpa [sub_eq_add_neg] using hminus
  have hb := reflection (v := -(y : ℤ)) uniq hp hc hcp op oa oc he (by simp) hneg
  simp only [mul_neg, ← sub_eq_add_neg] at hb
  refine ⟨hb.1, hb.2, ?_⟩
  intro hsq
  have hboth : p^2 ∣ (a*u + 8*c*y)*(a*u - 8*c*y) := by
    rw [product he]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hsq _)
  have hplus : p ∣ a*u + 8*c*y := by
    have hline : a*u - 8*c*y = p ∨ a*u - 8*c*y = -p := hb.1
    rw [sq, mul_comm (a*u + 8*c*y)] at hboth
    apply (mul_dvd_mul_iff_left hp.ne_zero).mp
    rcases hline with h | h
    · rwa [h] at hboth
    · rwa [h, neg_mul, dvd_neg] at hboth
  obtain ⟨h0, h1, h2⟩ := plus hplus
  exact ⟨by omega, h1, h2⟩
