import OMAReductions.R_OeisA1146_conjecture_R3

-- Credit: @ihor-sokoliuk
/-!
# Two gaps for the odd part

Raise the exponent to the largest power of two dividing k and write
k = 2^a b with b odd. Removing all but one block of length 4a from
the exponent produces a comparison between (b^4)^l and 2^(4a) 2^(4r).
Their difference is a multiple of k^4 - 1. Its sign determines two
different Diophantine obstructions. The multiplier cannot be small.
-/

namespace OMA.R_OeisA1146_conjecture_R3_H1_R2

/-- Passing to the largest allowed exponent costs no divisibility. -/
theorem raise_exponent {a b h : ℕ} (ho : Odd b) (hh : 2 ^ h ∣ 2 ^ a * b)
    (hd : (2 ^ a * b) ^ 4 - 1 ∣ 2 ^ (2 ^ h) - 1) :
    (2 ^ a * b) ^ 4 - 1 ∣ 2 ^ (2 ^ a) - 1 := by
  have hle : h ≤ a := by
    by_contra! hgt
    have d := (pow_dvd_pow 2 hgt).trans hh
    rw [pow_succ] at d
    exact ho.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (by positivity) d)
  obtain ⟨j, hj⟩ := pow_dvd_pow 2 hle
  apply hd.trans
  rw [hj, pow_mul]
  exact Nat.sub_one_dvd_pow_sub_one _ j

/-- Remove l blocks without dividing modulo AB - 1. -/
theorem remove_blocks {A B R l : ℕ} (hA : 1 < A) (hB : 1 < B) (hR : 0 < R)
    (hd : A * B - 1 ∣ A ^ (l + 1) * R - 1) :
    B ^ l ≡ A * R [MOD A * B - 1] := by
  have he : 1 ≡ A ^ (l + 1) * R [MOD A * B - 1] :=
    (Nat.modEq_iff_dvd' (by positivity : 0 < A ^ (l + 1) * R)).mpr hd
  have hAB : A * B ≡ 1 [MOD A * B - 1] := Nat.modEq_sub (by positivity : 0 < A * B)
  calc
    B ^ l = 1 * B ^ l := (one_mul _).symm
    _ ≡ A ^ (l + 1) * R * B ^ l [MOD A * B - 1] := he.mul_right _
    _ = (A * B) ^ l * (A * R) := by rw [mul_pow, pow_succ]; ring
    _ ≡ 1 ^ l * (A * R) [MOD A * B - 1] := (hAB.pow l).mul_right _
    _ = A * R := by simp

/-- The quotient l after removing the last whole block is positive.
If it vanished, B and R would be equal as residues below the modulus. -/
theorem block_parameters {a b : ℕ} (hb : 1 < b) (ho : Odd b)
    (hd : (2 ^ a * b) ^ 4 - 1 ∣ 2 ^ (2 ^ a) - 1) :
    ∃ l r : ℕ, 0 < l ∧ r < a ∧ 2 ^ a = 4 * (a * (l + 1) + r) ∧
      (b ^ 4) ^ l ≡ 2 ^ (4 * a) * 2 ^ (4 * r) [MOD 2 ^ (4 * a) * b ^ 4 - 1] := by
  rw [mul_pow, ← pow_mul, mul_comm a 4] at hd
  have hB := one_lt_pow₀ hb (by decide : 4 ≠ (0 : ℕ))
  have hbound : 2 ^ (4 * a) * b ^ 4 ≤ 2 ^ (2 ^ a) := by
    have big : 1 < (2 : ℕ) ^ (2 ^ a) := one_lt_pow₀ (by decide) (by positivity)
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hsize : 4 * a < 2 ^ a := by
    apply (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
    exact lt_of_lt_of_le (lt_mul_of_one_lt_right (by positivity) hB) hbound
  have ha : 4 ≤ a := by
    by_contra! small
    interval_cases a
    · have hb4 : 16 ≤ b ^ 4 := Nat.pow_le_pow_left hb 4
      norm_num at hbound
      omega
    all_goals norm_num at hsize
  obtain ⟨n, hn⟩ : 4 ∣ 2 ^ a := pow_dvd_pow 2 (show 2 ≤ a by omega)
  have hr := Nat.mod_lt n (by omega : 0 < a)
  have hq : 0 < n / a := Nat.div_pos (by omega) (by omega)
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  let r := n % a
  have he : 2 ^ a = 4 * (a * (l + 1) + r) := by
    rw [hn, ← Nat.succ_eq_add_one l, ← hl]
    exact congrArg (4 * ·) (Nat.div_add_mod n a).symm
  have hpow : 2 ^ (2 ^ a) = (2 ^ (4 * a)) ^ (l + 1) * 2 ^ (4 * r) := by
    rw [he, mul_add, ← mul_assoc, pow_add, pow_mul 2 (4 * a)]
  rw [hpow] at hd
  have hA : 1 < (2 : ℕ) ^ (4 * a) := one_lt_pow₀ (by decide) (by omega)
  have hR : (2 : ℕ) ^ (4 * r) < 2 ^ (4 * a) :=
    pow_lt_pow_right₀ (by decide) (by omega)
  have hcon := remove_blocks hA hB (by positivity) hd
  refine ⟨l, r, ?_, hr, he, hcon⟩
  by_contra! hlz
  have hl0 : l = 0 := by omega
  have step := hcon.mul_right (b ^ 4)
  rw [hl0, pow_zero, one_mul, mul_right_comm] at step
  have red : b ^ 4 ≡ 2 ^ (4 * r) [MOD 2 ^ (4 * a) * b ^ 4 - 1] := by
    refine step.trans ?_
    simpa using (Nat.modEq_sub (by positivity : 0 < 2 ^ (4 * a) * b ^ 4)).mul_right
      (2 ^ (4 * r))
  have eq : b ^ 4 = 2 ^ (4 * r) := by
    have lo := Nat.mul_le_mul_right (b ^ 4) (show 2 ≤ 2 ^ (4 * a) from hA)
    have hi := Nat.mul_le_mul_left (2 ^ (4 * a)) (show 2 ≤ b ^ 4 from hB)
    exact Nat.ModEq.eq_of_lt_of_lt red (by omega) (by omega)
  by_cases hzero : r = 0
  · simp [hzero] at eq
    omega
  · exact (ho.pow (n := 4)).not_two_dvd_nat (eq.symm ▸ dvd_pow_self 2 (by omega : 4 * r ≠ 0))

/-- Resolve the sign before estimating the size of the multiplier.
The two congruences on X provide different information in the second case. -/
theorem two_gaps {A B R X D : ℕ}
    (hB : 1 < B) (hR : 0 < R) (hr : R < A) (hD : 16 ≤ D) (hd : D ∣ A)
    (hx : X ≡ 1 [MOD D]) (hsmall : B < A → ¬ X ≡ 1 [MOD A])
    (hc : X ≡ A * R [MOD A * B - 1]) :
    (∃ s, D ∣ s + 1 ∧ 15 ≤ s ∧ 15 * (A * B) < X ∧ X = A * R + (A * B - 1) * s) ∨
    (∃ s, s ≡ 1 [MOD D] ∧ 17 ≤ s ∧ 16 * B < R ∧ A * R = X + (A * B - 1) * s) := by
  have hA : 16 ≤ A := hD.trans (Nat.le_of_dvd (by omega) hd)
  have hAB : A ≤ A * B - 1 := by
    have := Nat.mul_le_mul_left A (show 2 ≤ B from hB)
    omega
  have aux (s : ℕ) : (A * B - 1) * s + s = A * B * s := by
    simpa only [add_mul, one_mul] using
      congrArg (· * s) (show A * B - 1 + 1 = A * B by omega)
  rcases le_total (A * R) X with h | h
  · left
    obtain ⟨s, hs⟩ := (Nat.modEq_iff_exists_eq_add h).mp hc.symm
    have he : X + s = A * R + A * B * s := by rw [hs, add_assoc, aux]
    have hz : X + s ≡ 0 [MOD D] := by
      rw [he, Nat.modEq_zero_iff_dvd]
      exact dvd_add (hd.mul_right R) ((hd.mul_right B).mul_right s)
    have hdv : D ∣ s + 1 := by
      rw [add_comm, ← Nat.modEq_zero_iff_dvd]
      exact (hx.add_right s).symm.trans hz
    have h15 : 15 ≤ s := by have := Nat.le_of_dvd (by omega) hdv; omega
    have hh := Nat.mul_le_mul_left (A * B - 1) h15
    have hi := Nat.mul_le_mul_left A (show 1 ≤ R from hR)
    exact ⟨s, hdv, h15, by omega, hs⟩
  · right
    obtain ⟨s, hs⟩ := (Nat.modEq_iff_exists_eq_add h).mp hc
    have he : A * R + s = X + A * B * s := by rw [hs, add_assoc, aux]
    have hsR : s ≤ R := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < A)
      exact (Nat.mul_le_mul_right s hAB).trans (by omega)
    have hBR : B * s ≤ R := by
      by_contra! hgt
      have hh := Nat.mul_le_mul_left A hgt
      rw [Nat.mul_succ, ← mul_assoc A] at hh
      omega
    have hmod : s ≡ X [MOD A] := by
      calc
        s ≡ A * R + s [MOD A] := by simp [Nat.ModEq, Nat.add_mod]
        _ = X + A * B * s := he
        _ ≡ X [MOD A] := by simp [Nat.ModEq, Nat.add_mod, mul_assoc]
    have hm := (hmod.of_dvd hd).trans hx
    have hp : 1 ≤ s := by
      by_contra! hn
      have := hm.add_le_of_lt hn
      omega
    have hb : B < A := lt_of_le_of_lt
      ((Nat.le_mul_of_pos_right B hp).trans hBR) hr
    have hn : 1 < s := by
      by_contra! hn
      apply hsmall hb
      simpa only [show s = 1 by omega] using hmod.symm
    have h17 : 17 ≤ s := by have := hm.symm.add_le_of_lt hn; omega
    have h16 : 16 * B < R := by
      have := Nat.mul_le_mul_left B h17
      omega
    exact ⟨s, hm, h17, h16, hs⟩

/-- The lower valuation bound is uniform. For a small base there is also a
strict upper bound, which will exclude the exceptional multiplier one. -/
def H1 : Prop := ∀ a b l : ℕ, 1 < b → Odd b → 0 < l → 4 * l < 2 ^ a →
    let D := 2 ^ (4 + padicValNat 2 l)
    D ∣ 2 ^ (4 * a) ∧ (b ^ 4) ^ l ≡ 1 [MOD D] ∧
      (b < 2 ^ a → ¬ (b ^ 4) ^ l ≡ 1 [MOD 2 ^ (4 * a)])

/-- Above the comparison power the odd part must clear a gap of at least
fifteen moduli. The congruence also forces larger gaps when l is even. -/
def H2 : Prop := ∀ a b l r s : ℕ, 1 < b → Odd b → 0 < l → r < a →
    2 ^ a = 4 * (a * (l + 1) + r) →
    2 ^ (4 + padicValNat 2 l) ∣ s + 1 → 15 ≤ s →
    15 * (2 ^ (4 * a) * b ^ 4) < (b ^ 4) ^ l →
    (b ^ 4) ^ l ≠ 2 ^ (4 * a) * 2 ^ (4 * r) + (2 ^ (4 * a) * b ^ 4 - 1) * s

/-- Below the comparison power only small odd parts are possible.
In particular, this branch vanishes when the remainder r is zero. -/
def H3 : Prop := ∀ a b l r s : ℕ, 1 < b → Odd b → 0 < l → r < a →
    2 ^ a = 4 * (a * (l + 1) + r) →
    s ≡ 1 [MOD 2 ^ (4 + padicValNat 2 l)] → 17 ≤ s → 2 * b < 2 ^ r →
    2 ^ (4 * a) * 2 ^ (4 * r) ≠ (b ^ 4) ^ l + (2 ^ (4 * a) * b ^ 4 - 1) * s

theorem main : H1 → H2 → H3 → OMA.R_OeisA1146_conjecture_R3.H1 := by
  intro liftGap above below k h hk hh hd
  obtain ⟨a, b, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
  by_cases hone : b = 1
  · exact ⟨a, by rw [hone, mul_one]⟩
  have hb : 1 < b := by
    have := ho.pos
    omega
  obtain ⟨l, r, hl, hr, he, hc⟩ := block_parameters hb ho (raise_exponent ho hh hd)
  have hsize : 4 * l < 2 ^ a := by
    have := Nat.le_mul_of_pos_left (l + 1) (by omega : 0 < a)
    omega
  have hB : 1 < b ^ 4 := one_lt_pow₀ hb (by decide)
  have hR : 2 ^ (4 * r) < (2 : ℕ) ^ (4 * a) :=
    pow_lt_pow_right₀ (by decide) (by omega)
  have hD : 16 ≤ (2 : ℕ) ^ (4 + padicValNat 2 l) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_add_right 4 _)
  obtain ⟨hdv, hx, hne⟩ := liftGap a b l hb ho hl hsize
  have hsmall (h : b ^ 4 < 2 ^ (4 * a)) : ¬ (b ^ 4) ^ l ≡ 1 [MOD 2 ^ (4 * a)] := by
    apply hne
    by_contra! hn
    rw [mul_comm 4 a, pow_mul] at h
    exact (Nat.not_le_of_gt h) (Nat.pow_le_pow_left hn 4)
  exfalso
  rcases two_gaps hB (by positivity) hR hD hdv hx hsmall hc with
    ⟨s, hs, hs15, hlo, heq⟩ | ⟨s, hs, hs17, hhi, heq⟩
  · exact above a b l r s hb ho hl hr he hs hs15 hlo heq
  · have hbr : 2 * b < 2 ^ r := by
      rw [mul_comm 4 r, pow_mul] at hhi
      by_contra! hn
      have := Nat.pow_le_pow_left hn 4
      rw [mul_pow] at this
      exact (Nat.not_le_of_gt hhi) this
    exact below a b l r s hb ho hl hr he hs hs17 hbr heq

end OMA.R_OeisA1146_conjecture_R3_H1_R2
