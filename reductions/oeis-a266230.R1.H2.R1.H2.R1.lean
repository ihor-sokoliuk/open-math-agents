import OMAReductions.R_oeis_a266230_R1_H2_R1

-- Reduction oeis-a266230.R1.H2.R1.H2.R1 of step oeis-a266230.R1.H2.R1.H2
-- Credit: @ihor-sokoliuk

/-!
After @josephabickel's finite step, the two rays of @marcusbuffett
(R1, PR #20363) and several classes of @MBimrose (R3, PR #229985)
suggest treating all affine identities with monic cubic x, monic quadratic
y and positive leading coefficient for linear z. The parameter may be
translated. A zero slope gives a singleton target.
-/

namespace OMA.R_oeis_a266230_R1_H2_R1_H2_R1

/-- A fixed pair d,h gives an affine identity. Positivity of all three
coordinates holds on an exact final segment of the integer parameter. -/
def H1 : Prop :=
  ∀ d h : ℤ, 0 < d → Even d →
    let s := 3 * d * h * (h ^ 3 - d ^ 3)
    let c := 8 * d ^ 3 * h ^ 3 - h ^ 6 - d ^ 6 / 4
    ∃ L : ℤ, ∀ t : ℤ,
      (L ≤ t ↔ 0 < t ^ 3 + 3 * d * h * t + d ^ 3 / 2 ∧ 0 < t ^ 2 + 2 * d * h ∧ 0 < d * t - h ^ 2) ∧
      s * t + c + (t ^ 3 + 3 * d * h * t + d ^ 3 / 2) ^ 2 =
        (t ^ 2 + 2 * d * h) ^ 3 + (d * t - h ^ 2) ^ 3

/-- Remove every arithmetic ray in this family. Nonzero slopes require
one divisibility test and checking positivity at the forced quotient. -/
def H2 : Prop :=
  ∀ m : ℤ, 150 < m.natAbs → m ≠ 0 →
    (∀ r : ℕ, 2 ≤ r → ¬ (r : ℤ) ^ 6 ∣ m) →
    ¬ (m ≤ 5 ∧ m % 42 = 5) → ¬ (81 ≤ m ∧ m % 54 = 27) →
    (∀ d h : ℤ, 0 < d → Even d →
      ¬ (let s := 3 * d * h * (h ^ 3 - d ^ 3)
         let c := 8 * d ^ 3 * h ^ 3 - h ^ 6 - d ^ 6 / 4
         let t := (m - c) / s
         s ∣ m - c ∧ (s = 0 ∨ (0 < t ^ 3 + 3 * d * h * t + d ^ 3 / 2 ∧ 0 < t ^ 2 + 2 * d * h ∧ 0 < d * t - h ^ 2)))) →
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + x ^ 2 = y ^ 3 + z ^ 3

/-- For fixed parameters the arithmetic criterion is exactly a ray,
with no sign restrictions on its step. -/
theorem exact_ray (family : H1) (d h : ℤ) (hd : 0 < d) (he : Even d) :
    let s := 3 * d * h * (h ^ 3 - d ^ 3)
    let c := 8 * d ^ 3 * h ^ 3 - h ^ 6 - d ^ 6 / 4
    ∃ L : ℤ, ∀ m : ℤ,
      (s ∣ m - c ∧ (s = 0 ∨
        (let t := (m - c) / s
         0 < t ^ 3 + 3 * d * h * t + d ^ 3 / 2 ∧ 0 < t ^ 2 + 2 * d * h ∧ 0 < d * t - h ^ 2))) ↔
      ∃ k : ℕ, m = s * (L + k) + c := by
  intro s c
  obtain ⟨L, hL⟩ := family d h hd he
  refine ⟨L, fun m => ?_⟩
  constructor
  · rintro ⟨div, ok⟩
    rcases ok with hs | good
    · have e : m - c = 0 := zero_dvd_iff.mp (hs ▸ div)
      exact ⟨0, by rw [hs, zero_mul]; omega⟩
    · let t := (m - c) / s
      have ht := (hL t).1.mpr good
      refine ⟨(t-L).toNat, ?_⟩
      rw [show L + ((t - L).toNat : ℤ) = t by omega]
      have eq : s * t = m-c := Int.mul_ediv_cancel' div
      omega
  · rintro ⟨k, rfl⟩
    rw [add_sub_cancel_right]
    refine ⟨dvd_mul_right _ _, ?_⟩
    by_cases hs : s = 0
    · exact Or.inl hs
    · right
      rw [Int.mul_ediv_cancel_left _ hs]
      exact (hL _).1.mp (by omega)

theorem represent (family : H1) (m d h : ℤ) (hd : 0 < d) (he : Even d)
    (test :
    let s := 3 * d * h * (h ^ 3 - d ^ 3)
    let c := 8 * d ^ 3 * h ^ 3 - h ^ 6 - d ^ 6 / 4
    let t := (m - c) / s
    s ∣ m - c ∧ (s = 0 ∨ (0 < t ^ 3 + 3 * d * h * t + d ^ 3 / 2 ∧ 0 < t ^ 2 + 2 * d * h ∧ 0 < d * t - h ^ 2))) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + x ^ 2 = y ^ 3 + z ^ 3 := by
  let s := 3 * d * h * (h ^ 3 - d ^ 3)
  let c := 8 * d ^ 3 * h ^ 3 - h ^ 6 - d ^ 6 / 4
  obtain ⟨L, hL⟩ := family d h hd he
  obtain ⟨div, ok⟩ := test
  have hit : ∃ t ≥ L, m = s * t + c := by
    rcases ok with hs | good
    · change s = 0 at hs
      change s ∣ m - c at div
      rw [hs, zero_dvd_iff] at div
      exact ⟨L, le_rfl, by rw [hs, zero_mul]; omega⟩
    · exact ⟨(m-c)/s, (hL _).1.mpr good, by
        have eq : s * ((m-c)/s) = m-c := Int.mul_ediv_cancel' div
        rw [eq]; omega⟩
  obtain ⟨t, ht, hm⟩ := hit
  obtain ⟨hx, hy, hz⟩ := (hL t).1.mp ht
  refine ⟨_, _, _, hx, hy, hz, ?_⟩
  rw [hm]
  exact (hL t).2

theorem main : H1 → H2 → OMA.R_oeis_a266230_R1_H2_R1.H2 := by
  intro family rest m size nz free ex₁ ex₂
  by_cases hit : ∃ d h : ℤ, 0 < d ∧ Even d ∧
      (let s := 3 * d * h * (h ^ 3 - d ^ 3)
       let c := 8 * d ^ 3 * h ^ 3 - h ^ 6 - d ^ 6 / 4
       let t := (m - c) / s
       s ∣ m - c ∧ (s = 0 ∨ (0 < t ^ 3 + 3 * d * h * t + d ^ 3 / 2 ∧ 0 < t ^ 2 + 2 * d * h ∧ 0 < d * t - h ^ 2)))
  · obtain ⟨d, h, hd, he, test⟩ := hit
    exact represent family m d h hd he test
  · exact rest m size nz free ex₁ ex₂ fun d h hd he test => hit ⟨d, h, hd, he, test⟩

/-- Coefficient comparison in the centered case. The evaluations at
0, ±1, ±2 suffice after the degree-six and degree-five terms cancel. -/
theorem centered (d B C F J s c : ℤ) (hd : 0 < d)
    (P : ∀ t : ℤ, s * t + c + (t ^ 3 + B * t + C) ^ 2 =
      (t ^ 2 + F) ^ 3 + (d * t + J) ^ 3) :
    Even d ∧ ∃ h : ℤ, B = 3 * d * h ∧ C = d ^ 3 / 2 ∧ F = 2 * d * h ∧ J = -h ^ 2 := by
  have a : 2 * B = 3 * F := by
    have h : 24 * (2 * B - 3 * F) = 0 := by
      linear_combination P 2 + P (-2) - 4 * P 1 - 4 * P (-1) + 6 * P 0
    omega
  have b : 2 * C = d ^ 3 := by
    have h : 12 * (2 * C - d ^ 3) = 0 := by
      linear_combination P 2 - P (-2) - 2 * P 1 + 2 * P (-1)
    omega
  have j : (B - F) ^ 2 = d ^ 2 * (-J) := by
    have h : 6 * ((B - F) ^ 2 - d ^ 2 * (-J)) = 0 := by
      linear_combination 2 * P 0 - P 1 - P (-1) + (4 * B + 2) * a
    omega
  have even : Even d := by
    apply (Int.even_pow' (n := 3) (by decide)).mp
    rw [← b]
    exact even_iff_two_dvd.mpr (dvd_mul_right _ _)
  obtain ⟨h, hh⟩ := (Int.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    (show d ^ 2 ∣ (B-F) ^ 2 from ⟨-J, j⟩)
  have hj : J = -h ^ 2 := by
    rw [hh, mul_pow] at j
    have := mul_left_cancel₀ (show d ^ 2 ≠ 0 by positivity) j
    omega
  refine ⟨even, h, ?_, by omega, ?_, hj⟩ <;> linarith only [a, hh]

/-- Every affine identity with integral monic cubic and quadratic
and positive slope d for the linear polynomial is an integer translate
of the displayed family. No assertion about other degree patterns is made. -/
theorem classify (d A B C E F J s c : ℤ) (hd : 0 < d)
    (P : ∀ t : ℤ, s * t + c + (t ^ 3 + A * t ^ 2 + B * t + C) ^ 2 =
      (t ^ 2 + E * t + F) ^ 3 + (d * t + J) ^ 3) :
    Even d ∧ ∃ l h : ℤ, ∀ u : ℤ,
      (u ^ 3 + A * u ^ 2 + B * u + C =
        (u + l) ^ 3 + 3 * d * h * (u + l) + d ^ 3 / 2) ∧
      (u ^ 2 + E * u + F = (u + l) ^ 2 + 2 * d * h) ∧
      (d * u + J = d * (u + l) - h ^ 2) := by
  have top : 120 * (2 * A - 3 * E) = 0 := by
    linear_combination P 5 - 5 * P 4 + 10 * P 3 - 10 * P 2 + 5 * P 1 - P 0
  let l := A - E
  have ha : A = 3 * l := by unfold l; omega
  have he : E = 2 * l := by unfold l; omega
  have Q : ∀ t : ℤ, s * t + (c - s * l) +
      (t ^ 3 + (B - 3 * l ^ 2) * t + (C + 2 * l ^ 3 - B * l)) ^ 2 =
      (t ^ 2 + (F - l ^ 2)) ^ 3 + (d * t + (J - d * l)) ^ 3 := by
    intro t
    have ht := P (t - l)
    rw [ha, he] at ht
    linear_combination ht
  obtain ⟨even, h, hb, hc, hf, hj⟩ := centered _ _ _ _ _ _ _ hd Q
  refine ⟨even, l, h, fun u => ⟨?_, ?_, ?_⟩⟩
  · rw [ha]
    linear_combination (u + l) * hb + hc
  · rw [he]
    linear_combination hf
  · linear_combination hj

/-- Every positive point on any such identity passes the arithmetic test.
This is the converse direction for the whole class, including translations. -/
theorem detected (family : H1) (d A B C E F J s c u : ℤ) (hd : 0 < d)
    (P : ∀ t : ℤ, s * t + c + (t ^ 3 + A * t ^ 2 + B * t + C) ^ 2 =
      (t ^ 2 + E * t + F) ^ 3 + (d * t + J) ^ 3)
    (hx : 0 < u ^ 3 + A * u ^ 2 + B * u + C)
    (hy : 0 < u ^ 2 + E * u + F) (hz : 0 < d * u + J) :
    Even d ∧ ∃ h : ℤ,
      let m := s * u + c
      let step := 3 * d * h * (h ^ 3 - d ^ 3)
      let base := 8 * d ^ 3 * h ^ 3 - h ^ 6 - d ^ 6 / 4
      let t := (m - base) / step
      step ∣ m - base ∧ (step = 0 ∨ (0 < t ^ 3 + 3 * d * h * t + d ^ 3 / 2 ∧ 0 < t ^ 2 + 2 * d * h ∧ 0 < d * t - h ^ 2)) := by
  obtain ⟨he, l, h, form⟩ := classify _ _ _ _ _ _ _ _ _ hd P
  obtain ⟨eqx, eqy, eqz⟩ := form u
  obtain ⟨L, hL⟩ := family d h hd he
  refine ⟨he, h, ?_⟩
  intro m step base t
  have eq := P u
  rw [eqx, eqy, eqz] at eq
  have diff : m - base = step * (u+l) := by
    have idt := (hL (u+l)).2
    unfold m base step
    linarith only [eq, idt]
  refine ⟨⟨u+l, diff⟩, ?_⟩
  by_cases h0 : step = 0
  · exact Or.inl h0
  · right
    unfold t
    rw [diff, Int.mul_ediv_cancel_left _ h0]
    exact ⟨eqx ▸ hx, eqy ▸ hy, eqz ▸ hz⟩

/-- New descending ray, taking d=4, h=3, t=u+10. -/
theorem descending (u : ℤ) (hu : 0 ≤ u) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (-1249 - 1332*u) + x^2 = y^3 + z^3 := by
  refine ⟨u^3 + 30*u^2 + 336*u + 1392, u^2 + 20*u + 124, 4*u + 31,
    by positivity, by positivity, by positivity, ?_⟩
  ring

/-- New ascending ray, taking d=6, h=−1, t=u+4. -/
theorem ascending (u : ℤ) (hu : 0 ≤ u) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (2231 + 3906*u) + x^2 = y^3 + z^3 := by
  refine ⟨u^3 + 12*u^2 + 30*u + 100, u^2 + 8*u + 4, 6*u + 23,
    by positivity, by positivity, by positivity, ?_⟩
  ring

/-- Both starting points satisfy all hypotheses of the parent and are
also outside the thirteen explicit residue classes of the root R3. -/
theorem fresh (m : ℤ) (hm : m = -1249 ∨ m = 2231) :
    150 < m.natAbs ∧ m ≠ 0 ∧ (∀ r : ℕ, 2 ≤ r → ¬ (r : ℤ)^6 ∣ m) ∧
    ¬ (m ≤ 5 ∧ m % 42 = 5) ∧ ¬ (81 ≤ m ∧ m % 54 = 27) ∧
    ¬ (m % 72 = 0 ∨ m % 336 = 272 ∨ m % 336 = 320 ∨ m % 192 = 112 ∨
      m % 4032 = 3440 ∨ m % 6144 = 1024 ∨ (m % 192 = 176 ∧ -16 ≤ m) ∨
      (m % 342 = 299 ∧ 2693 ≤ m) ∨ (m % 630 = 47 ∧ 677 ≤ m) ∨
      (m % 756 = 243 ∧ m ≤ -1269) ∨ (m % 780 = 23 ∧ 803 ≤ m)) := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro r hr hd
    have div := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_pow, Int.natAbs_natCast] at div
    have le := Nat.le_of_dvd (show 0 < m.natAbs by omega) div
    have small : r < 4 := by
      by_contra! h
      have ge := Nat.pow_le_pow_left h 6
      omega
    interval_cases r <;> rcases hm with rfl | rfl <;> revert hd <;> decide
  · rcases hm with rfl | rfl <;> decide

end OMA.R_oeis_a266230_R1_H2_R1_H2_R1
