import OMAReductions.R_oeis_a282863_R1

-- Credit: @ihor-sokoliuk

namespace OMA.R_oeis_a282863_R1_H2_R2

/-- The signed midpoint change of variables, including the parity of the square root. -/
def H1 : Prop :=
  ∀ n : ℕ, (∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    ∃ m : ℤ, (72 * x ^ 3 + (y - z) ^ 3 : ℤ) = (2 * m) ^ 2) ↔
    ∃ (x u w : ℕ) (d t : ℤ), d.natAbs ≤ u ∧
      n = x ^ 2 + 2 * d.natAbs ^ 2 + 2 * u ^ 2 + w ^ 2 ∧
      (9 * (x : ℤ) ^ 3 + d ^ 3) = 2 * t ^ 2

/-- Coverage by shifted binary norms away from the three simplest families.
The shift follows a quartic progression on each coprime signed direction. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    (∀ s u w : ℕ, s ^ 2 ≤ u → n ≠ 3 * s ^ 4 + 2 * u ^ 2 + w ^ 2) →
    (∀ s u w : ℕ, n ≠ 4 * s ^ 4 + 2 * u ^ 2 + w ^ 2) →
    (∀ s u w : ℕ, 2 * s ^ 2 ≤ u → n ≠ 8 * s ^ 4 + 2 * u ^ 2 + w ^ 2) →
    ∃ (a h e s u w : ℕ) (b : ℤ), Nat.Coprime a b.natAbs ∧ Squarefree h ∧
      0 < e ∧ 0 < s ∧ 2 * (9 * (a : ℤ) ^ 3 + b ^ 3) = (h : ℤ) * e ^ 2 ∧
      h * s ^ 2 * b.natAbs ≤ u ∧
      n = (a ^ 2 + 2 * b.natAbs ^ 2) * h ^ 2 * s ^ 4 + 2 * u ^ 2 + w ^ 2

lemma square_part (c : ℕ) (hc : 0 < c) :
    ∃ h e : ℕ, Squarefree h ∧ 0 < e ∧ c = h * e ^ 2 := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases hs : Squarefree c
    · exact ⟨c, 1, hs, by decide, by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p, hp, r, heq⟩ := hs
    have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at heq; omega)
    have hl : r < c := by
      rw [heq]
      simpa using Nat.mul_lt_mul_of_pos_right (show 1 < p * p by nlinarith [hp.two_le]) hr
    obtain ⟨h, e, hsf, he, hmul⟩ := ih r hl hr
    exact ⟨h, p * e, hsf, mul_pos hp.pos he, by rw [heq, hmul]; ring⟩

lemma cancel_square (a b : ℕ) (hb : 0 < b) : IsSquare (a * b ^ 2) ↔ IsSquare a := by
  constructor
  · rw [isSquare_iff_exists_sq, isSquare_iff_exists_sq]
    rintro ⟨c, hc⟩
    have div : b ^ 2 ∣ c ^ 2 := by rw [← hc]; exact dvd_mul_left (b ^ 2) a
    obtain ⟨k, rfl⟩ :=
      (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp div
    refine ⟨k, Nat.eq_of_mul_eq_mul_right (pow_pos hb 2) ?_⟩
    rw [hc, mul_pow, mul_comm]
  · exact fun h => h.mul (IsSquare.sq _)

/-- Exactly one square class of positive scalings for a positive direction coefficient. -/
lemma scale_iff {g h e : ℕ} (hg : 0 < g) (hs : Squarefree h) (he : 0 < e) :
    IsSquare (g ^ 3 * (h * e ^ 2)) ↔ ∃ s : ℕ, 0 < s ∧ g = h * s ^ 2 := by
  rw [show g ^ 3 * (h * e ^ 2) = g * h * (g * e) ^ 2 by ring,
    cancel_square _ _ (mul_pos hg he), isSquare_iff_exists_sq]
  constructor
  · rintro ⟨c, hc⟩
    have div : h ∣ c ^ 2 := by rw [← hc]; exact dvd_mul_left _ _
    obtain ⟨s, rfl⟩ := (hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp div
    have eq : g = h * s ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hs.ne_zero)
      rw [hc]
      ring
    exact ⟨s, Nat.pos_of_ne_zero (by rintro rfl; simp at eq; omega), eq⟩
  · rintro ⟨s, _, rfl⟩
    exact ⟨h * s, by ring⟩

lemma primitive (x : ℕ) (d : ℤ) (hn : x ≠ 0 ∨ d ≠ 0) :
    ∃ (g a : ℕ) (b : ℤ), 0 < g ∧ Nat.Coprime a b.natAbs ∧
      x = g * a ∧ d = (g : ℤ) * b := by
  let g := Nat.gcd x d.natAbs
  have hg : 0 < g := by
    rcases hn with hx | hd
    · exact Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hx)
    · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hd)
  let a := x / g
  let m := d.natAbs / g
  have hx : x = g * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hd : d.natAbs = g * m := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have co : Nat.Coprime a m := Nat.coprime_div_gcd_div_gcd hg
  have hcast := congrArg (fun n : ℕ => (n : ℤ)) hd
  push_cast at hcast
  by_cases h : 0 ≤ d
  · exact ⟨g, a, m, hg, by simpa using co, hx, by omega⟩
  · exact ⟨g, a, -(m : ℤ), hg, by simpa using co, hx, by rw [mul_neg]; omega⟩

lemma primitive_ne_zero (a : ℕ) (b : ℤ) (co : Nat.Coprime a b.natAbs) :
    2 * (9 * (a : ℤ) ^ 3 + b ^ 3) ≠ 0 := by
  intro he
  have eq : b ^ 3 = -(9 * (a : ℤ) ^ 3) := by linarith
  have cubes : b.natAbs ^ 3 = 9 * a ^ 3 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs eq
  have div : a ∣ b.natAbs ^ 3 := by
    rw [cubes]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3 ≠ 0)) _
  have ha := Nat.gcd_eq_left div
  rw [(co.pow_right 3).gcd_eq_one] at ha
  rw [← ha] at cubes
  by_cases h : b.natAbs ≤ 2
  · have := Nat.pow_le_pow_left h 3
    norm_num at cubes this
    omega
  · have := Nat.pow_le_pow_left (show 3 ≤ b.natAbs by omega) 3
    norm_num at cubes this
    omega

/-- The cubic condition on a signed ray is equivalent to a square condition on the
scale times a fixed coefficient, with the square root automatically even. -/
lemma ray_iff (g a : ℕ) (b : ℤ) :
    (∃ t : ℤ, 9 * ((g : ℤ) * a) ^ 3 + ((g : ℤ) * b) ^ 3 = 2 * t ^ 2) ↔
    ∃ v : ℤ, (g : ℤ) ^ 3 * (2 * (9 * (a : ℤ) ^ 3 + b ^ 3)) = v ^ 2 := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨2 * t, by linarith⟩
  · rintro ⟨v, hv⟩
    have dv : (2 : ℤ) ∣ v ^ 2 := by
      rw [← hv]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    obtain ⟨t, ht⟩ := Int.prime_two.dvd_of_dvd_pow dv
    rw [ht] at hv
    exact ⟨t, by linarith⟩

lemma classify_ray {g a : ℕ} {b : ℤ} (hg : 0 < g) (co : Nat.Coprime a b.natAbs) :
    (∃ t : ℤ, 9 * ((g : ℤ) * a) ^ 3 + ((g : ℤ) * b) ^ 3 = 2 * t ^ 2) ↔
    ∃ h e s : ℕ, Squarefree h ∧ 0 < e ∧ 0 < s ∧
      2 * (9 * (a : ℤ) ^ 3 + b ^ 3) = (h : ℤ) * e ^ 2 ∧ g = h * s ^ 2 := by
  rw [ray_iff]
  constructor
  · rintro ⟨v, hv⟩
    let C := 2 * (9 * (a : ℤ) ^ 3 + b ^ 3)
    have hC : 0 < C := by
      have gp : 0 < (g : ℤ) ^ 3 := by positivity
      have hnn : 0 ≤ (g : ℤ) ^ 3 * C := hv.symm ▸ sq_nonneg v
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hnn gp) (primitive_ne_zero a b co).symm
    obtain ⟨h, e, hs, he, eq⟩ := square_part C.natAbs (Int.natAbs_pos.mpr hC.ne')
    have eq' : C = (h : ℤ) * e ^ 2 := by
      have := congrArg (fun k : ℕ => (k : ℤ)) eq
      simpa [abs_of_pos hC] using this
    have sq : IsSquare (g ^ 3 * (h * e ^ 2)) := by
      rw [isSquare_iff_exists_sq, ← eq]
      refine ⟨v.natAbs, ?_⟩
      simpa [Int.natAbs_mul, Int.natAbs_pow, C] using congrArg Int.natAbs hv
    obtain ⟨s, hsp, gs⟩ := (scale_iff hg hs he).mp sq
    exact ⟨h, e, s, hs, he, hsp, eq', gs⟩
  · rintro ⟨h, e, s, _, _, _, eq, gs⟩
    refine ⟨(g : ℤ) * h * s * e, ?_⟩
    rw [eq, gs]
    push_cast
    ring

/-- Extract a primitive direction and quartic norm shift from any witness outside
the zero direction. This is the reverse implication for the open coverage input. -/
lemma necessary (mid : H1) (tail : OMA.R_oeis_a282863_R1.H2) : H2 := by
  intro n hn _ h4 _
  obtain ⟨x, u, w, d, t, hd, he, ht⟩ := (mid n).mp (tail n hn)
  have nz : x ≠ 0 ∨ d ≠ 0 := by
    by_contra! bad
    apply h4 0 u w
    simpa [bad.1, bad.2] using he
  obtain ⟨g, a, b, hg, co, rfl, rfl⟩ := primitive x d nz
  rw [Int.natCast_mul] at ht
  obtain ⟨h, e, s, hs, ep, sp, eq, rfl⟩ := (classify_ray hg co).mp ⟨t, ht⟩
  refine ⟨a, h, e, s, u, w, b, co, hs, ep, sp, eq, ?_, ?_⟩
  · simpa [Int.natAbs_mul] using hd
  · rw [he, Int.natAbs_mul, Int.natAbs_natCast]
    ring

theorem main : H1 → H2 → OMA.R_oeis_a282863_R1.H2 := by
  intro mid cover n hn
  apply (mid n).mpr
  by_cases h3 : ∀ s u w : ℕ, s ^ 2 ≤ u → n ≠ 3 * s ^ 4 + 2 * u ^ 2 + w ^ 2
  case neg =>
    push Not at h3
    obtain ⟨s, u, w, hu, he⟩ := h3
    refine ⟨s ^ 2, u, w, -((s : ℤ) ^ 2), 2 * (s : ℤ) ^ 3, ?_, ?_, ?_⟩
    · simpa [Int.natAbs_pow] using hu
    · rw [he, Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast]
      ring
    · push_cast
      ring
  by_cases h4 : ∀ s u w : ℕ, n ≠ 4 * s ^ 4 + 2 * u ^ 2 + w ^ 2
  case neg =>
    push Not at h4
    obtain ⟨s, u, w, he⟩ := h4
    refine ⟨2 * s ^ 2, u, w, 0, 6 * (s : ℤ) ^ 3, by simp, ?_, ?_⟩
    · rw [he, Int.natAbs_zero]
      ring
    · push_cast
      ring
  by_cases h8 : ∀ s u w : ℕ, 2 * s ^ 2 ≤ u → n ≠ 8 * s ^ 4 + 2 * u ^ 2 + w ^ 2
  case neg =>
    push Not at h8
    obtain ⟨s, u, w, hu, he⟩ := h8
    refine ⟨0, u, w, ↑(2 * s ^ 2 : ℕ), 2 * (s : ℤ) ^ 3, ?_, ?_, ?_⟩
    · rw [Int.natAbs_natCast]
      exact hu
    · rw [he, Int.natAbs_natCast]
      ring
    · push_cast
      ring
  obtain ⟨a, h, e, s, u, w, b, co, hs, ep, sp, eq, hu, he⟩ := cover n hn h3 h4 h8
  have hg : 0 < h * s ^ 2 := mul_pos (Nat.pos_of_ne_zero hs.ne_zero) (pow_pos sp 2)
  obtain ⟨t, ht⟩ := (classify_ray hg co).mpr ⟨h, e, s, hs, ep, sp, eq, rfl⟩
  refine ⟨h * s ^ 2 * a, u, w, (↑(h * s ^ 2 : ℕ) : ℤ) * b, t, ?_, ?_, ?_⟩
  · simpa [Int.natAbs_mul] using hu
  · rw [he, Int.natAbs_mul, Int.natAbs_natCast]
    ring
  · rw [Int.natCast_mul]
    exact ht

end OMA.R_oeis_a282863_R1_H2_R2
