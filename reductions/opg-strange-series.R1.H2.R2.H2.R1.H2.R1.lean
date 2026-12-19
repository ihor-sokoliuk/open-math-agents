import OMAReductions.R_opg_strange_series_R1_H2_R2_H2_R1

/-!
# A cycle test and a local parity estimate for accelerated Collatz

The first test concerns a return before the first successful prefix.
The second asks for a weaker local density threshold only at sufficiently high
values, with a bound depending on the initial value.
-/

namespace OMA.R_opg_strange_series_R1_H2_R2_H2_R1_H2_R1

/-- Any cycle completely observed before success must have strictly negative drift. -/
def H1 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  let C := fun m j : ℕ => ((Finset.range j).filter (fun i => T^[i] m % 2 = 1)).card
  ∀ n : ℕ, 1000 ≤ n → n % 9 = 1 →
    n % 256 ∈ ([27, 31, 47, 71, 91, 103, 111, 127, 155, 159, 167, 191, 231, 239, 251, 255] : List ℕ) →
    n % 4096 ∉ ([231, 287, 347, 367, 383, 423, 507, 583, 615, 815, 879, 923, 935, 999, 1019, 1311, 1371, 1391, 1435, 1447, 1531, 1607, 1647, 1703, 1787, 1823, 1839, 1947, 2023, 2031, 2203, 2239, 2335, 2351, 2395, 2415, 2471, 2555, 2587, 2591, 2631, 2863, 2907, 2971, 2975, 3047, 3119, 3143, 3359, 3419, 3439, 3495, 3559, 3579, 3655, 3675, 3887, 3911, 3995, 4071] : List ℕ) →
    ∀ i L : ℕ, 1 ≤ L → T^[L] (T^[i] n) = T^[i] n →
      (∀ k : ℕ, 1 ≤ k → k ≤ i + L → 17 * k < 27 * C n k) →
      3 ^ C (T^[i] n) L < 2 ^ L →
      27 * C (T^[i] n) L < 17 * L

/-- Uniform height along one pre-success path. Local lengths may depend on the position. -/
def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  let C := fun m j : ℕ => ((Finset.range j).filter (fun i => T^[i] m % 2 = 1)).card
  ∀ n : ℕ, 1000 ≤ n → n % 9 = 1 →
    n % 256 ∈ ([27, 31, 47, 71, 91, 103, 111, 127, 155, 159, 167, 191, 231, 239, 251, 255] : List ℕ) →
    n % 4096 ∉ ([231, 287, 347, 367, 383, 423, 507, 583, 615, 815, 879, 923, 935, 999, 1019, 1311, 1371, 1391, 1435, 1447, 1531, 1607, 1647, 1703, 1787, 1823, 1839, 1947, 2023, 2031, 2203, 2239, 2335, 2351, 2395, 2415, 2471, 2555, 2587, 2591, 2631, 2863, 2907, 2971, 2975, 3047, 3119, 3143, 3359, 3419, 3439, 3495, 3559, 3579, 3655, 3675, 3887, 3911, 3995, 4071] : List ℕ) →
    ∃ B : ℕ, ∀ i : ℕ, B ≤ T^[i] n →
      (∀ k : ℕ, 1 ≤ k → k ≤ i → 17 * k < 27 * C n k) →
      ∃ L : ℕ, 1 ≤ L ∧ 100 * C (T^[i] n) L ≤ 63 * L

open Function Finset

theorem count_step (T : ℕ → ℕ) (m j : ℕ) :
    ((range (j+1)).filter (fun i => T^[i] m % 2 = 1)).card =
      ((range j).filter (fun i => T^[i] m % 2 = 1)).card + T^[j] m % 2 := by
  rw [range_add_one, filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
    omega
  · omega

theorem count_append (T : ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (h0 : ∀ m, C m 0 = 0)
    (hs : ∀ m j, C m (j+1) = C m j + T^[j] m % 2)
    (n i L : ℕ) : C n (L + i) = C n i + C (T^[i] n) L := by
  induction L with
  | zero => simp [h0]
  | succ L ih =>
    rw [Nat.succ_add, hs, ih, hs, iterate_add_apply, add_assoc]

theorem cycle_gap (T : ℕ → ℕ)
    (ht : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (C : ℕ → ℕ → ℕ) (h0 : ∀ m, C m 0 = 0)
    (hs : ∀ m j, C m (j+1) = C m j + T^[j] m % 2)
    (m L : ℕ) (hm : 0 < m) (hl : 1 ≤ L) (he : T^[L] m = m) :
    3 ^ C m L < 2 ^ L := by
  have low (j : ℕ) : 3 ^ C m j * m ≤ 2 ^ j * T^[j] m := by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      rw [hs, iterate_succ_apply', ht, pow_succ]
      by_cases h : T^[j] m % 2 = 0
      · rw [if_pos h, h, add_zero, mul_assoc, show 2 * (T^[j] m / 2) = T^[j] m by omega]
        exact ih
      · rw [if_neg h, show T^[j] m % 2 = 1 by omega, pow_succ]
        have hstep : 2 * ((3 * T^[j] m + 1) / 2) = 3 * T^[j] m + 1 := by omega
        rw [mul_assoc (2 ^ j), hstep]
        nlinarith [Nat.zero_le (2 ^ j)]
  have hle := low L
  rw [he] at hle
  have hu : 3 ^ C m L ≤ 2 ^ L := le_of_mul_le_mul_right hle hm
  have hodd : Odd (3 ^ C m L : ℕ) := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow
  obtain ⟨a, ha⟩ := hodd
  obtain ⟨b, hb⟩ : 2 ∣ (2 : ℕ) ^ L := dvd_pow_self _ (by omega)
  omega

theorem high_bound (T : ℕ → ℕ)
    (ht : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (C : ℕ → ℕ → ℕ) (h0 : ∀ m, C m 0 = 0)
    (hs : ∀ m j, C m (j+1) = C m j + T^[j] m % 2)
    (m : ℕ) (hm : ∀ j : ℕ, 1000 ≤ T^[j] m) (L : ℕ) :
    2 ^ L * T^[L] m * 1000 ^ C m L ≤ m * 3001 ^ C m L := by
  induction L with
  | zero => simp [h0]
  | succ j ih =>
    rw [hs, iterate_succ_apply', ht, pow_succ]
    by_cases h : T^[j] m % 2 = 0
    · rw [if_pos h, h, add_zero, mul_assoc (2 ^ j), show 2 * (T^[j] m / 2) = T^[j] m by omega]
      exact ih
    · rw [if_neg h, show T^[j] m % 2 = 1 by omega, pow_succ, pow_succ]
      have hstep : 2 * ((3 * T^[j] m + 1) / 2) * 1000 ≤ T^[j] m * 3001 := by
        have := hm j
        omega
      calc
        _ = 2 ^ j * 1000 ^ C m j * (2 * ((3 * T^[j] m + 1) / 2) * 1000) := by ring
        _ ≤ 2 ^ j * 1000 ^ C m j * (T^[j] m * 3001) := Nat.mul_le_mul_left _ hstep
        _ = (2 ^ j * T^[j] m * 1000 ^ C m j) * 3001 := by ring
        _ ≤ (m * 3001 ^ C m j) * 3001 := Nat.mul_le_mul_right _ ih
        _ = _ := by ring

theorem ratio_gap (L o : ℕ) (hl : 1 ≤ L) (hd : 100 * o ≤ 63 * L) :
    3001 ^ o < 2 ^ L * 1000 ^ o := by
  by_cases ho : o = 0
  · subst o
    simpa using Nat.one_lt_pow (by omega : L ≠ 0) (by decide : 1 < 2)
  have hb : (3001 : ℕ) ^ 63 < 2 ^ 100 * 1000 ^ 63 := by decide
  have hu : (3001 ^ o) ^ 63 < (2 ^ L * 1000 ^ o) ^ 63 := by
    calc
      _ = (3001 ^ 63) ^ o := by rw [← pow_mul, ← pow_mul, Nat.mul_comm o]
      _ < (2 ^ 100 * 1000 ^ 63) ^ o := Nat.pow_lt_pow_left hb ho
      _ = 2 ^ (100 * o) * 1000 ^ (63 * o) := by rw [mul_pow, pow_mul, pow_mul]
      _ ≤ 2 ^ (63 * L) * 1000 ^ (63 * o) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd)
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 63 L, Nat.mul_comm 63 o]
  exact lt_of_not_ge (fun h ↦ hu.not_ge (Nat.pow_le_pow_left h 63))

theorem before_return (T : ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (h0 : ∀ m, C m 0 = 0)
    (hs : ∀ m j, C m (j+1) = C m j + T^[j] m % 2)
    (n i L : ℕ) (hl : 1 ≤ L) (he : T^[L] (T^[i] n) = T^[i] n)
    (hdrift : 27 * C (T^[i] n) L < 17 * L) :
    ∃ j : ℕ, 1 ≤ j ∧ 27 * C n j ≤ 17 * j := by
  have hadd (k : ℕ) : C n (k * L + i) = C n i + k * C (T^[i] n) L := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, add_assoc, count_append T C h0 hs n (L + i) (k * L),
        iterate_add_apply, he, count_append T C h0 hs n i L, Nat.succ_mul]
      rw [count_append T C h0 hs n i (k * L)] at ih
      omega
  let k := 27 * C n i + 1
  have hk : 0 < k := by unfold k; omega
  refine ⟨k * L + i, by have := Nat.mul_pos hk hl; omega, ?_⟩
  rw [hadd]
  have hb := Nat.mul_le_mul_left k hdrift
  have hsize : 27 * C n i < k := by unfold k; omega
  nlinarith only [hb, hsize, Nat.zero_le i]

theorem high_tail (f : ℕ → ℕ) (hsep : ∀ i j, i < j → f i ≠ f j) (B : ℕ) :
    ∃ N, ∀ i, N ≤ i → B ≤ f i := by
  induction B with
  | zero => exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ j, f j = B
    · obtain ⟨j, hj⟩ := h
      refine ⟨N + j + 1, ?_⟩
      intro i hi
      have := hsep j i (by omega)
      have := hN i (by omega)
      omega
    · refine ⟨N, ?_⟩
      intro i hi
      exact Nat.lt_of_le_of_ne (hN i hi) (fun he ↦ h ⟨i, he.symm⟩)

/-- Every nonrepeating natural sequence has arbitrarily high suffix minima. -/
theorem suffix_min (f : ℕ → ℕ) (hsep : ∀ i j, i < j → f i ≠ f j) (B : ℕ) :
    ∃ i, B ≤ f i ∧ ∀ j, f i ≤ f (j + i) := by
  classical
  obtain ⟨N, hN⟩ := high_tail f hsep B
  have hex : ∃ m, ∃ i, N ≤ i ∧ f i = m := ⟨f N, N, le_rfl, rfl⟩
  obtain ⟨i, hi, he⟩ := Nat.find_spec hex
  refine ⟨i, hN i hi, ?_⟩
  intro j
  rw [he]
  exact Nat.find_min' hex ⟨j + i, by omega, rfl⟩

theorem main : H1 → H2 → OMA.R_opg_strange_series_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 n hn h9 h256 h4096
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  let C := fun m j : ℕ => ((range j).filter (fun i => T^[i] m % 2 = 1)).card
  change ∃ j : ℕ, 1 ≤ j ∧ 27 * C n j ≤ 17 * j
  have ht : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2 := fun _ ↦ rfl
  have h0 : ∀ m, C m 0 = 0 := by simp [C]
  have hs := count_step T
  have hpos (i : ℕ) : 0 < T^[i] n := by
    induction i with
    | zero => simpa using (show 0 < n by omega)
    | succ i ih =>
      rw [iterate_succ_apply', ht]
      split <;> omega
  by_contra! hbad
  have hsep : ∀ i j, i < j → T^[i] n ≠ T^[j] n := by
    intro i j hij he
    have hl : 1 ≤ j - i := by omega
    have hret : T^[j-i] (T^[i] n) = T^[i] n := by
      rw [← iterate_add_apply, Nat.sub_add_cancel hij.le, ← he]
    have hg := cycle_gap T ht C h0 hs _ _ (hpos i) hl hret
    have hdrift := h1 n hn h9 h256 h4096 i (j-i) hl hret (fun k hk _ ↦ hbad k hk) hg
    obtain ⟨j', hj', hd⟩ := before_return T C h0 hs n i (j-i) hl hret hdrift
    exact (hbad j' hj').not_ge hd
  obtain ⟨B, hb⟩ := h2 n hn h9 h256 h4096
  obtain ⟨i, hi, hmin⟩ := suffix_min (fun j ↦ T^[j] n) hsep (1000 + B)
  let m := T^[i] n
  have hm : 1000 + B ≤ m := hi
  have hge (j : ℕ) : m ≤ T^[j] m := by
    change T^[i] n ≤ T^[j] (T^[i] n)
    rw [← iterate_add_apply]
    exact hmin j
  obtain ⟨L, hl, hd⟩ := hb i (show B ≤ m by omega) (fun k hk _ ↦ hbad k hk)
  have hg := ratio_gap L (C m L) hl hd
  have hu := high_bound T ht C h0 hs m (fun j ↦ by have := hge j; omega) L
  have hlt : m * 3001 ^ C m L < 2 ^ L * T^[L] m * 1000 ^ C m L := by
    calc
      _ < m * (2 ^ L * 1000 ^ C m L) := Nat.mul_lt_mul_of_pos_left hg (by omega)
      _ = 2 ^ L * m * 1000 ^ C m L := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hge L))
  exact hlt.not_ge hu

end OMA.R_opg_strange_series_R1_H2_R2_H2_R1_H2_R1

