import OMAReductions.R_oeis_a266230_R1_H2_R1_H2_R1

-- Step oeis-a266230.R1.H2.R1.H2.R1.H1
-- Credit: @ihor-sokoliuk

/-!
For negative h the cubic need not be positive as soon as the other two
coordinates are positive. It is already increasing there. Choose the
least simultaneous positive parameter, using an explicit upper bound.
-/

theorem OMA.solution : OMA.R_oeis_a266230_R1_H2_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_oeis_a266230_R1_H2_R1_H2_R1.H1
  intro d h hd he s c
  obtain ⟨a, ha⟩ := even_iff_two_dvd.mp he
  have half : d ^ 3 / 2 = 4 * a ^ 3 := by
    rw [ha, show (2 * a)^3 = 2 * (4*a^3) by ring, Int.mul_ediv_cancel_left _ (by decide)]
  have quarter : d ^ 6 / 4 = 16 * a ^ 6 := by
    rw [ha, show (2 * a)^6 = 4 * (16*a^6) by ring, Int.mul_ediv_cancel_left _ (by decide)]
  let P := fun t : ℤ => 0 < t ^ 3 + 3 * d * h * t + d ^ 3 / 2 ∧ 0 < t ^ 2 + 2 * d * h ∧ 0 < d * t - h ^ 2
  have start : ∃ n : ℕ, P n := by
    let t := 1 + h ^ 2 + 3 * |d * h|
    have a0 := sq_nonneg h
    have a1 := abs_nonneg (d * h)
    have a2 := neg_le_abs (d * h)
    have ht : 1 ≤ t := by unfold t; omega
    have hhigh : h ^ 2 < t := by unfold t; omega
    have ht2 : t ≤ t ^ 2 := by nlinarith
    have hc : 0 < t ^ 2 + 3 * d * h := by
      rw [mul_assoc]
      have aux : 0 < t + 3 * (d*h) := by dsimp [t]; omega
      omega
    have hy : 0 < t ^ 2 + 2 * d * h := by nlinarith only [hc, ht2, ht]
    have hhalf : 0 ≤ d ^ 3 / 2 := by
      rw [half]
      have : 0 < a := by omega
      positivity
    refine ⟨t.toNat, ?_⟩
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ t)]
    refine ⟨?_, hy, ?_⟩
    · nlinarith only [hhalf, mul_pos (show 0 < t by omega) hc]
    · nlinarith only [show 1 ≤ d by omega, ht, hhigh]
  have positive : ∀ u, P u → 0 < u := by
    intro u hu
    by_contra! h
    have hle := mul_nonpos_of_nonneg_of_nonpos hd.le h
    exact (not_lt.mpr (sub_nonpos.mpr (hle.trans (sq_nonneg _)))) hu.2.2
  have mono : ∀ u v, P u → u ≤ v → P v := by
    intro u v hu huv
    have pu := positive u hu
    have sq : u ^ 2 ≤ v ^ 2 := by nlinarith
    have prod : u ^ 2 ≤ u * v := by nlinarith
    have inc : 0 ≤ v ^ 2 + u * v + u ^ 2 + 3 * d * h := by
      nlinarith only [hu.2.1, sq, prod, sq_nonneg u]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith only [hu.1, mul_nonneg (sub_nonneg.mpr huv) inc]
    · nlinarith only [hu.2.1, sq]
    · nlinarith only [hu.2.2, mul_le_mul_of_nonneg_left huv hd.le]
  refine ⟨(Nat.find start : ℤ), fun t => ⟨?_, ?_⟩⟩
  · constructor
    · exact mono _ _ (Nat.find_spec start)
    · intro ht
      have pt := positive t ht
      have hnat : P t.toNat := by rwa [Int.toNat_of_nonneg pt.le]
      have := Nat.find_min' start hnat
      omega
  · unfold s c
    rw [half, quarter, ha]
    ring
