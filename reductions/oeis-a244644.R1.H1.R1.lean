import OMAReductions.R_oeis_a244644_R1

/-!
# Sparse upper records for the Archimedes transition

A bad approximation must minimize the positive normalized error even
against many future indices. The integer spacing of the powers and a
factor of three from congruence modulo three imply a gap between any
two candidates. The parent estimate is due to @cellwithdeath.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_oeis_a244644_R1_H1_R1

/-- Only strict upper records that persist well beyond their own index.
The cross products compare the powers after division by ten to the
corresponding index. No small-error assumption enters the record test. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1024 < n → Real.pi^3/108*(10:ℝ)^n < 4^k →
    (∀ m j : ℕ, 5^m ≤ 7*50^n → (m ≠ n ∨ j ≠ k) →
      Real.pi^3/108*(10:ℝ)^m < 4^j → (4:ℕ)^k * 10^m < 4^j * 10^n) →
    Real.pi^2/90 < (4:ℝ)^k - Real.pi^3/108*10^n

/-- A finite range with arbitrary exponent k. -/
def H2 : Prop :=
  ∀ n k : ℕ, n ≤ 1024 → Real.pi^3/108*(10:ℝ)^n < 4^k →
    Real.pi^2/90 < (4:ℝ)^k - Real.pi^3/108*10^n

/-- The powers cannot be equal, since the right side contains a factor 5. -/
theorem distinct_powers (j k d : ℕ) (hd : 0 < d) :
    (4:ℕ)^j ≠ 4^k * 10^d := by
  intro he
  have h5 : 5 ∣ (4:ℕ)^j := by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_pow (by decide : 5 ∣ 10) hd.ne') _
  exact (by decide : ¬ (5:ℕ) ∣ 4) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5)

/-- After division by 2^d the powers are still congruent modulo 3. -/
theorem integer_gap (k j d : ℕ) (hd : 0 < d) (hk : k + d ≤ j)
    (hj : (4:ℕ)^j ≤ 4^k * 10^d) :
    (4:ℕ)^j + 4^k * 2^d * 3 ≤ 4^k * 10^d := by
  have hs := lt_of_le_of_ne hj (distinct_powers j k d hd)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  have ha : (4:ℕ)^(k+d+r) = 4^k * 2^d * (2^d * 4^r) := by
    rw [pow_add, pow_add, show (4:ℕ)^d = 2^d * 2^d by rw [← mul_pow]; norm_num]
    ring
  have hb : (4:ℕ)^k * 10^d = 4^k * 2^d * 5^d := by
    rw [mul_assoc, ← mul_pow]
    norm_num
  rw [ha, hb] at hs ⊢
  have hlt : (2:ℕ)^d * 4^r < 5^d := Nat.lt_of_mul_lt_mul_left hs
  have hcon : (2:ℕ)^d * 4^r ≡ 5^d [MOD 3] := by
    have h := ((by decide : (2:ℕ) ≡ 5 [MOD 3]).pow d).mul
      ((by decide : (4:ℕ) ≡ 1 [MOD 3]).pow r)
    simpa using h
  unfold Nat.ModEq at hcon
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

/-- A bad index cannot be matched from above by a normalized power
at a future index n+d before the stated exponential gap. -/
theorem future_gap {C b : ℝ} (hb : 0 < b) (hC : 7*b < 3*C)
    (n k d j : ℕ) (hd : 0 < d)
    (h₀ : C*10^n < (4:ℝ)^k) (h₁ : (4:ℝ)^k - C*10^n ≤ b)
    (h₂ : C*10^(n+d) < (4:ℝ)^j)
    (h₃ : (4:ℕ)^j ≤ 4^k*10^d) : 7*(10:ℕ)^n < 5^d := by
  have hc : 0 < C := by linarith
  have hCn : C ≤ C * 10^n := le_mul_of_one_le_right hc.le (one_le_pow₀ (by norm_num))
  have hlarge : 7*b*10^n < 3*(4:ℝ)^k := by
    linarith only [mul_lt_mul_of_pos_right hC (show 0 < (10:ℝ)^n by positivity), h₀]
  have hjk : k + d ≤ j := by
    by_contra! hj
    have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hj.le
    rw [pow_add] at hpow h₂
    have hten : 2*(4:ℝ)^d ≤ 10^d := by
      calc
        (2:ℝ)*4^d ≤ 2^d*4^d := mul_le_mul_of_nonneg_right
          (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd) (by positivity)
        _ ≤ (10:ℝ)^d := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) d
    have htwo : (4:ℝ)^k < 2*(C*10^n) := by linarith
    linarith only [hpow, h₂, mul_lt_mul_of_pos_right htwo (show 0 < (4:ℝ)^d by positivity),
      mul_le_mul_of_nonneg_left hten (show 0 ≤ C*10^n by positivity)]
  have hi : (4:ℝ)^j + 4^k*2^d*3 ≤ 4^k*10^d := by
    exact_mod_cast integer_gap k j d hd hjk h₃
  rw [pow_add] at h₂
  have hgap : (4:ℝ)^k*2^d*3 < b*10^d := by
    linarith only [hi, h₂,
      mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (10:ℝ)^d by positivity)]
  rw [show (10:ℝ)^d = 2^d*5^d by rw [← mul_pow]; norm_num] at hgap
  have h : 7*(10:ℝ)^n < 5^d := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ b*2^d by positivity)
    linarith only [hgap, mul_lt_mul_of_pos_right hlarge (show 0 < (2:ℝ)^d by positivity)]
  exact_mod_cast h

/-- The record condition uses no error tolerance, and compares both
earlier and later powers. -/
theorem record_of_close {C b : ℝ} (hb : 0 < b) (hb' : b < 1) (hC : 7*b < 3*C)
    (n k : ℕ) (h₀ : C*10^n < (4:ℝ)^k) (h₁ : (4:ℝ)^k - C*10^n ≤ b) :
    ∀ m j : ℕ, 5^m ≤ 7*50^n → (m ≠ n ∨ j ≠ k) →
      C*10^m < (4:ℝ)^j → (4:ℕ)^k * 10^m < 4^j * 10^n := by
  intro m j hcut hne hpos
  rcases le_or_gt m n with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hstep : C*10^(m+d) < (4:ℝ)^j * 10^d := by
      rw [pow_add, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hpos (by positivity)
    have hs : (4:ℕ)^k < 4^j * 10^d + 1 := by
      exact_mod_cast (show (4:ℝ)^k < 4^j * 10^d + 1 by linarith)
    have hd : (4:ℕ)^k ≠ 4^j * 10^d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp only [pow_zero, mul_one] at *
        intro he
        have hj := (pow_right_strictMono₀ (by decide : (1:ℕ) < 4)).injective he
        omega
      · exact distinct_powers k j d hd
    rw [pow_add, mul_comm ((10:ℕ)^m), ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.le
    have hd : 0 < d := by omega
    have hsmall : (5:ℕ)^d ≤ 7*10^n := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (5:ℕ)^n by positivity)
      rw [show (5:ℕ)^n*(7*10^n) = 7*50^n by
        rw [show (50:ℕ) = 5*10 by decide, mul_pow]; ring]
      rwa [← pow_add]
    have hh : (4:ℕ)^k*10^d < 4^j := by
      by_contra! hj
      exact (future_gap hb hC n k d j hd h₀ h₁ hpos hj).not_ge hsmall
    rw [pow_add, mul_comm ((10:ℕ)^n), ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hh (by positivity)

/-- Even without either power being bad, distinct record candidates have
a multiplicative gap in their indices. -/
theorem records_spaced {C : ℝ} (n k d l : ℕ) (hd : 0 < d)
    (hn : C*10^n < (4:ℝ)^k) (hn' : C*10^(n+d) < (4:ℝ)^l)
    (hr : ∀ m j : ℕ, 5^m ≤ 7*50^n → (m ≠ n ∨ j ≠ k) →
      C*10^m < (4:ℝ)^j → (4:ℕ)^k * 10^m < 4^j * 10^n)
    (hr' : ∀ m j : ℕ, 5^m ≤ 7*50^(n+d) → (m ≠ n+d ∨ j ≠ l) →
      C*10^m < (4:ℝ)^j → (4:ℕ)^l * 10^m < 4^j * 10^(n+d)) :
    7*(10:ℕ)^n < 5^d ∧ n < d := by
  have hgap : 7*(10:ℕ)^n < 5^d := by
    by_contra! hh
    have h₁ : (5:ℕ)^(n+d) ≤ 7*50^n := by
      rw [pow_add, show (50:ℕ) = 5*10 by decide, mul_pow]
      exact (Nat.mul_le_mul_left _ hh).trans_eq (by ring)
    have h₂ : (5:ℕ)^n ≤ 7*50^(n+d) := by
      calc
        _ ≤ (50:ℕ)^n := Nat.pow_le_pow_left (by decide) _
        _ ≤ (50:ℕ)^(n+d) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ _ := by omega
    exact (hr (n+d) l h₁ (Or.inl (by omega)) hn').not_ge
      (hr' n k h₂ (Or.inl (by omega)) hn).le
  refine ⟨hgap, ?_⟩
  by_contra! hle
  have hf : (5:ℕ)^d ≤ 5^n := Nat.pow_le_pow_right (by decide) hle
  have ht : (5:ℕ)^n ≤ 10^n := Nat.pow_le_pow_left (by decide) n
  omega

theorem main : H1 → H2 → OMA.R_oeis_a244644_R1.H1 := by
  intro h1 h2 n k hpos
  rcases le_or_gt n 1024 with hn | hn
  · exact h2 n k hn hpos
  by_contra! hbad
  have hb : 0 < Real.pi^2 / 90 := by positivity
  have hb' : Real.pi^2 / 90 < 1 := by
    have hh := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2
    linarith
  have hC : 7*(Real.pi^2/90) < 3*(Real.pi^3/108) := by
    linarith [mul_lt_mul_of_pos_right Real.pi_gt_three (sq_pos_of_pos Real.pi_pos),
      sq_pos_of_pos Real.pi_pos]
  exact hbad.not_gt (h1 n k hn hpos (record_of_close hb hb' hC n k hpos hbad))

end OMA.R_oeis_a244644_R1_H1_R1


