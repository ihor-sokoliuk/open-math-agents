import OMAReductions.R_oeis_a338263_R1

/-!
# Fourth-power descent and the two parity branches for A338263

A zero coordinate survives arbitrary dilation. Otherwise a square dilation preserves
the coordinate condition, and doubling calls for a twice-square coordinate.
-/

namespace OMA.R_oeis_a338263_R1_H2_R2

/-- The odd target after removing fourth powers and zero-coordinate solutions. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 8 = 7 → (∀ d : ℕ, 1 < d → ¬ d ^ 4 ∣ m) →
    (¬ ∃ w x y z : ℕ, m = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (3 * x + 7 * y + 10 * z)) ∧ (x = 0 ∨ y = 0 ∨ z = 0)) →
    ∃ w x y z : ℕ, w % 2 = 1 ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      m = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (3 * x + 7 * y + 10 * z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z)

/-- The odd-weight branch at four times the target, needed only when doubling is impossible. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 8 = 7 → (∀ d : ℕ, 1 < d → ¬ d ^ 4 ∣ m) →
    (¬ ∃ w x y z : ℕ, m = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (3 * x + 7 * y + 10 * z)) ∧
      (IsSquare (2 * w) ∨ IsSquare (2 * x) ∨ IsSquare (2 * y) ∨ IsSquare (2 * z))) →
    ∃ w x y z : ℕ, w % 2 = 1 ∧ 4 * m = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (3 * x + 7 * y + 10 * z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z)

theorem scale (a w x y z : ℕ)
    (h : IsSquare (w * (3 * x + 7 * y + 10 * z)))
    (hs : IsSquare (a * w) ∨ IsSquare (a * x) ∨ IsSquare (a * y) ∨ IsSquare (a * z)) :
    ∃ u v p q : ℕ, a ^ 2 * (2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) =
      2 * u ^ 2 + v ^ 2 + p ^ 2 + q ^ 2 ∧
      IsSquare (u * (3 * v + 7 * p + 10 * q)) ∧
      (IsSquare u ∨ IsSquare v ∨ IsSquare p ∨ IsSquare q) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨a * w, a * x, a * y, a * z, by ring, ⟨a * r, ?_⟩, hs⟩
  calc
    _ = a ^ 2 * (w * (3 * x + 7 * y + 10 * z)) := by ring
    _ = _ := by rw [hr]; ring

theorem zero_dilate (d w x y z : ℕ)
    (h : IsSquare (w * (3 * x + 7 * y + 10 * z))) (hz : x = 0 ∨ y = 0 ∨ z = 0) :
    ∀ t ∈ ({d ^ 2 * (2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2),
      4 * (d ^ 2 * (2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2))} : Finset ℕ),
    ∃ u v p q : ℕ, t = 2 * u ^ 2 + v ^ 2 + p ^ 2 + q ^ 2 ∧
      IsSquare (u * (3 * v + 7 * p + 10 * q)) ∧
      (IsSquare u ∨ IsSquare v ∨ IsSquare p ∨ IsSquare q) := by
  have aux (a : ℕ) : IsSquare (a * w) ∨ IsSquare (a * x) ∨
      IsSquare (a * y) ∨ IsSquare (a * z) := by
    have h0 : IsSquare (a * 0) := ⟨0, by simp⟩
    rcases hz with rfl | rfl | rfl
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inl h0))
    · exact Or.inr (Or.inr (Or.inr h0))
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact scale d w x y z h (aux d)
  · rw [← mul_assoc, show 4 * d ^ 2 = (2 * d) ^ 2 by ring]
    exact scale (2 * d) w x y z h (aux _)

theorem fourth_scale (n d : ℕ)
    (h : ∃ w x y z : ℕ, n = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (3 * x + 7 * y + 10 * z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z)) :
    ∃ w x y z : ℕ, d ^ 4 * n = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (3 * x + 7 * y + 10 * z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z) := by
  obtain ⟨w, x, y, z, rfl, hp, hs⟩ := h
  have lift (a : ℕ) (ha : IsSquare a) : IsSquare (d ^ 2 * a) := by
    obtain ⟨r, rfl⟩ := ha
    exact ⟨d * r, by ring⟩
  rw [show d ^ 4 = (d ^ 2) ^ 2 by ring]
  exact scale _ _ _ _ _ hp (hs.imp (lift w) (Or.imp (lift x) (Or.imp (lift y) (lift z))))

theorem descent_residue {n d : ℕ} (h : (d ^ 4 * n) % 8 = 7) : n % 8 = 7 := by
  rw [Nat.mul_mod, Nat.pow_mod] at h
  have hu : d % 8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases d % 8 <;> norm_num at h <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a338263_R1.H2 := by
  intro h1 h2 m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm t ht
    by_cases hfree : ∀ d : ℕ, 1 < d → ¬ d ^ 4 ∣ m
    · by_cases hz : ∃ w x y z : ℕ, m = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
          IsSquare (w * (3 * x + 7 * y + 10 * z)) ∧ (x = 0 ∨ y = 0 ∨ z = 0)
      · obtain ⟨w, x, y, z, he, hp, h0⟩ := hz
        rw [he] at ht
        exact zero_dilate 1 w x y z hp h0 t (by simpa using ht)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · obtain ⟨w, x, y, z, _, _, _, _, h⟩ := h1 _ hm hfree hz
        exact ⟨w, x, y, z, h⟩
      by_cases hb : ∃ w x y z : ℕ, m = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
          IsSquare (w * (3 * x + 7 * y + 10 * z)) ∧
          (IsSquare (2 * w) ∨ IsSquare (2 * x) ∨ IsSquare (2 * y) ∨ IsSquare (2 * z))
      · obtain ⟨w, x, y, z, he, hp, hs⟩ := hb
        rw [he]
        exact scale 2 w x y z hp hs
      obtain ⟨w, x, y, z, _, h⟩ := h2 m hm hfree hb
      exact ⟨w, x, y, z, h⟩
    · push Not at hfree
      obtain ⟨d, hd, n, he⟩ := hfree
      rw [he] at hm ht
      have hn : 0 < n := Nat.pos_of_ne_zero (by intro hn; rw [hn] at hm; simp at hm)
      have hlt : n < m := by
        rw [he]
        simpa using Nat.mul_lt_mul_of_pos_right (show 1 < d ^ 4 by exact one_lt_pow₀ hd (by decide)) hn
      have h := ih n hlt (descent_residue hm)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact fourth_scale n d (h n (by simp))
      · rw [mul_left_comm]
        exact fourth_scale (4 * n) d (h _ (by simp))

/-- An infinite family with two shape parameters and arbitrary dilation.
For odd d these targets are all 7 modulo 8. -/
theorem polynomial_family (a b d : ℕ) :
    let x := 12 * (a + 3 * b) ^ 2 + 16 * a + 8 * b + 2
    let z := 12 * b + 1
    let m := d ^ 2 * (2 + x ^ 2 + z ^ 2)
    ∀ t ∈ ({m, 4 * m} : Finset ℕ),
    ∃ u v p q : ℕ, t = 2 * u ^ 2 + v ^ 2 + p ^ 2 + q ^ 2 ∧
      IsSquare (u * (3 * v + 7 * p + 10 * q)) ∧
      (IsSquare u ∨ IsSquare v ∨ IsSquare p ∨ IsSquare q) := by
  intro x z m
  have hp : IsSquare (1 * (3 * x + 7 * 0 + 10 * z)) :=
    ⟨6 * (a + 3 * b) + 4, by unfold x z; ring⟩
  simpa [m] using zero_dilate d 1 x 0 z hp (Or.inr (Or.inl rfl))

theorem squares_mod_eight (u : ℕ) :
    (u % 2 = 0 ∧ (u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 4)) ∨
    (u % 2 = 1 ∧ u ^ 2 % 8 = 1) := by
  rw [Nat.pow_mod, show u % 2 = u % 8 % 2 by omega]
  have h : u % 8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases u % 8 <;> norm_num

theorem odd_weight (m w x y z : ℕ) (hm : m % 8 = 7)
    (he : m = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) : w % 2 = 1 := by
  have hw := squares_mod_eight w
  have hx := squares_mod_eight x
  have hy := squares_mod_eight y
  have hz := squares_mod_eight z
  omega

theorem family_residue (a b d : ℕ) (hd : d % 2 = 1) :
    let x := 12 * (a + 3 * b) ^ 2 + 16 * a + 8 * b + 2
    let z := 12 * b + 1
    d ^ 2 * (2 + x ^ 2 + z ^ 2) % 8 = 7 := by
  intro x z
  have h1 : d ^ 2 % 8 = 1 := by have := squares_mod_eight d; omega
  have h2 : z ^ 2 % 8 = 1 := by
    have ho : z % 2 = 1 := by unfold z; omega
    have := squares_mod_eight z
    omega
  have h3 : x ^ 2 % 8 = 4 := by
    have hx : x % 8 = 2 ∨ x % 8 = 6 := by unfold x; omega
    rw [Nat.pow_mod]
    rcases hx with hx | hx <;> rw [hx]
  rw [Nat.mul_mod, h1, one_mul]
  omega

theorem square_mod_four (u : ℕ) :
    (u % 2 = 0 ∧ u ^ 2 % 4 = 0) ∨ (u % 2 = 1 ∧ u ^ 2 % 4 = 1) := by
  rw [Nat.pow_mod, show u % 2 = u % 4 % 2 by omega]
  have h : u % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases u % 4 <;> norm_num

theorem cancel_square_four (n : ℕ) (h : IsSquare (4 * n)) : IsSquare n := by
  obtain ⟨r, hr⟩ := h
  rw [← pow_two] at hr
  have he : r % 2 = 0 := by
    have := square_mod_four r
    omega
  obtain ⟨s, hs⟩ : ∃ s, r = 2 * s := ⟨r / 2, by omega⟩
  refine ⟨s, ?_⟩
  rw [hs, show (2 * s) ^ 2 = 4 * (s * s) by ring] at hr
  omega

theorem twice_square_iff (u : ℕ) : IsSquare (2 * u) ↔ ∃ s, u = 2 * (s * s) := by
  constructor
  · rintro ⟨r, hr⟩
    rw [← pow_two] at hr
    have he : r % 2 = 0 := by
      have := square_mod_four r
      omega
    obtain ⟨s, hs⟩ : ∃ s, r = 2 * s := ⟨r / 2, by omega⟩
    refine ⟨s, ?_⟩
    rw [hs, show (2 * s) ^ 2 = 4 * (s * s) by ring] at hr
    omega
  · rintro ⟨s, rfl⟩
    exact ⟨2 * s, by ring⟩

/-- Conversely an even w at 4m forces all coordinates even.
After halving, a doubled coordinate is square. -/
theorem even_descent (m w x y z : ℕ) (hw : w % 2 = 0)
    (he : 4 * m = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2)
    (hp : IsSquare (w * (3 * x + 7 * y + 10 * z)))
    (hs : IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z) :
    ∃ a b c e : ℕ, m = 2 * a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 ∧
      IsSquare (a * (3 * b + 7 * c + 10 * e)) ∧
      (IsSquare (2 * a) ∨ IsSquare (2 * b) ∨ IsSquare (2 * c) ∨ IsSquare (2 * e)) := by
  have even : x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0 := by
    have ha := square_mod_four w
    have hb := square_mod_four x
    have hc := square_mod_four y
    have hd := square_mod_four z
    omega
  obtain ⟨a, rfl⟩ : ∃ a, w = 2 * a := ⟨w / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, x = 2 * b := ⟨x / 2, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, y = 2 * c := ⟨y / 2, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, z = 2 * e := ⟨z / 2, by omega⟩
  refine ⟨a, b, c, e, ?_, ?_, hs⟩
  · have hu : 4 * m = 4 * (2 * a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) := by rw [he]; ring
    omega
  · apply cancel_square_four
    rw [show 4 * (a * (3 * b + 7 * c + 10 * e)) =
      2 * a * (3 * (2 * b) + 7 * (2 * c) + 10 * (2 * e)) by ring]
    exact hp

/-- The two residual conditions are necessary as well as sufficient. -/
theorem exact_criterion : OMA.R_oeis_a338263_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor
    · intro m hm _ hn
      obtain ⟨w, x, y, z, he, hp, hs⟩ := h m hm m (by simp)
      have hz : ¬ (x = 0 ∨ y = 0 ∨ z = 0) := fun hz ↦ hn ⟨w, x, y, z, he, hp, hz⟩
      exact ⟨w, x, y, z, odd_weight m w x y z hm he, by omega, by omega, by omega, he, hp, hs⟩
    · intro m hm _ hn
      obtain ⟨w, x, y, z, he, hp, hs⟩ := h m hm (4 * m) (by simp)
      by_cases hw : w % 2 = 0
      · exact (hn (even_descent m w x y z hw he hp hs)).elim
      · exact ⟨w, x, y, z, by omega, he, hp, hs⟩
  · exact fun h ↦ main h.1 h.2

end OMA.R_oeis_a338263_R1_H2_R2

