import OMAReductions.R_OeisA249609_conjecture_R2
import Mathlib

-- Reduction OeisA249609.conjecture.R2.H2.R2
-- Credit: @ihor-sokoliuk
-- Parent and digit concatenation: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R2.lean

/-!
For a = 7 or 8 put n = a + 315 t X, with t positive and X = 2^e.
After removing powers of two, the coefficients of the polynomials for
columns nine and ten are integral. Their negative degrees are

  (7,9)  1,2,3     (7,10)  3,4,5
  (8,9)  none      (8,10)  1,2,3

A run of three negative coefficients gives three complemented blocks.
Once the radix is larger than the coefficients, each complemented block
gains one set bit when e increases by one. In particular, column ten
rules out one whole parity of e. For seed seven, opposite parities of
the two columns at the initial width rule out every larger exponent.

The common width uses the leading coefficient 315^10 / 14175 of the
scaled tenth column. The proof verifies each polynomial identity against
the falling factorial and establishes all digit bounds before splitting.
-/
namespace OMA.R_OeisA249609_conjecture_R2_H2_R2

-- Binary concatenation from the parent reduction.
private lemma join_bits (high k low : ℕ) (hlow : low < 2 ^ k) :
    (Nat.digits 2 (high * 2 ^ k + low)).count 1 =
      (Nat.digits 2 high).count 1 + (Nat.digits 2 low).count 1 := by
  by_cases hhigh : high = 0
  · simp [hhigh]
  have hlen := (Nat.digits_length_le_iff (by norm_num : 1 < (2 : ℕ)) low).mpr hlow
  have h := Nat.digits_append_zeroes_append_digits (b := 2) (m := high) (n := low)
    (k := k - (Nat.digits 2 low).length) (by norm_num) (Nat.pos_of_ne_zero hhigh)
  rw [Nat.add_sub_of_le hlen] at h
  rw [show high * 2 ^ k + low = low + 2 ^ k * high by ac_rfl, ← h]
  simp [List.count_replicate, Nat.add_comm]

private lemma strip_shift (high k : ℕ) :
    (Nat.digits 2 (high * 2 ^ k)).count 1 = (Nat.digits 2 high).count 1 := by
  simpa using join_bits high k 0 (by positivity)

private lemma complement (e a : ℕ) (ha : a < 2 ^ e) :
    (Nat.digits 2 (2 ^ e - 1 - a)).count 1 + (Nat.digits 2 a).count 1 = e := by
  induction e generalizing a with
  | zero =>
    norm_num at ha
    simp [ha]
  | succ e ih =>
    rw [pow_succ] at ha ⊢
    have h := ih (a/2) (by omega)
    have hl := join_bits (a/2) 1 (a%2) (by norm_num; omega)
    have hr := join_bits (2^e-1-a/2) 1 (1-a%2) (by norm_num)
    rw [show a/2*2^1+a%2 = a by omega] at hl
    rw [show (2^e-1-a/2)*2^1+(1-a%2) = 2^e*2-1-a by omega] at hr
    rw [hr, hl]
    rcases (show a%2=0 ∨ a%2=1 by omega) with h0 | h0 <;>
      simp [h0] <;> omega

/-- A negative run of three coefficients costs exactly three extra set bits
when the radix doubles. The initial borrow changes only the bottom and top
magnitudes by one. -/
lemma three_borrows (u e a b c : ℕ) (ha : 0 < a) (ha' : a ≤ 2^e)
    (hb : b < 2^e) (hc : c < 2^e) :
    let w := fun x : ℕ => (Nat.digits 2 x).count 1
    w (((u*2^e + (2^e-1-c))*2^e + (2^e-1-b))*2^e + (2^e-a)) +
      w (a-1) + w b + w c = w u + 3*e := by
  dsimp only
  rw [join_bits _ e _ (by omega), join_bits _ e _ (by omega), join_bits _ e _ (by omega)]
  have ha'' := complement e (a-1) (by omega)
  rw [show 2^e-1-(a-1)=2^e-a by omega] at ha''
  have := complement e b hb
  have := complement e c hc
  omega


set_option maxHeartbeats 1000000 in
private lemma formula_7_9 (t e : ℕ) (ht : 0 < t) (he : 10770650185222265625 * t^9 < 2^e) :
    let w := fun x : ℕ => (Nat.digits 2 x).count 1
    w ((7 + 315*t*2^e).choose 9) + w (560 * t^1 - 1) + w (280980 * t^2) + w (705600 * t^3) =
      w (22097903625 * t^4 - 1) +
      w (5260832600625 * t^5) +
      w (564448283831250 * t^6) +
      w (31913037585843750 * t^7) +
      w (923198587304765625 * t^8) +
      w (10770650185222265625 * t^9) + 3*e := by
  dsimp only
  have h1 : 560 * t^1 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h2 : 280980 * t^2 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h3 : 705600 * t^3 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h4 : 22097903625 * t^4 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h5 : 5260832600625 * t^5 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h6 : 564448283831250 * t^6 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h7 : 31913037585843750 * t^7 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h8 : 923198587304765625 * t^8 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have ha : 0 < 560 * t^1 := by positivity
  have hf : 0 < 22097903625 * t^4 := by positivity
  have ht' : 315 ≤ 315*t*2^e :=
    le_trans (show 315 ≤ 315*t by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  let u := (((((10770650185222265625 * t^9 * 2^e +
      (923198587304765625 * t^8)) * 2^e +
      (31913037585843750 * t^7)) * 2^e +
      (564448283831250 * t^6)) * 2^e +
      (5260832600625 * t^5)) * 2^e +
      (22097903625 * t^4 - 1))
  let m := ((u * 2^e + (2^e-1-705600 * t^3))*2^e +
      (2^e-1-280980 * t^2))*2^e + (2^e-560 * t^1)
  have hid : (7+315*t*2^e).choose 9 * 2^7 = m * 2^e := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2835 by decide)
    rw [mul_comm _ (2^7), ← mul_assoc, show 2835 * 2^7 = Nat.factorial 9 by decide,
        ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_succ _ 8,
        Nat.descFactorial_succ _ 7,
        Nat.descFactorial_succ _ 6,
        Nat.descFactorial_succ _ 5,
        Nat.descFactorial_succ _ 4,
        Nat.descFactorial_succ _ 3,
        Nat.descFactorial_succ _ 2,
        Nat.descFactorial_succ _ 1,
        Nat.descFactorial_succ _ 0, Nat.descFactorial_zero]
    dsimp only [m, u]
    zify [h1.le, show 1 ≤ 2^e by omega, show 280980 * t^2 ≤ 2^e-1 by omega,
      show 705600 * t^3 ≤ 2^e-1 by omega, hf, show 0 ≤ 7+315*t*2^e by omega,
      show 1 ≤ 7+315*t*2^e by omega,
      show 2 ≤ 7+315*t*2^e by omega,
      show 3 ≤ 7+315*t*2^e by omega,
      show 4 ≤ 7+315*t*2^e by omega,
      show 5 ≤ 7+315*t*2^e by omega,
      show 6 ≤ 7+315*t*2^e by omega,
      show 7 ≤ 7+315*t*2^e by omega,
      show 8 ≤ 7+315*t*2^e by omega]
    ring
  rw [← strip_shift ((7+315*t*2^e).choose 9) 7, hid, strip_shift]
  have hh := three_borrows u e _ _ _ ha h1.le h2 h3
  dsimp only [m, u] at hh ⊢
  rw [join_bits _ e (22097903625 * t^4 - 1) (by omega),
    join_bits _ e _ h5,
    join_bits _ e _ h6,
    join_bits _ e _ h7,
    join_bits _ e _ h8] at hh
  omega

set_option maxHeartbeats 1000000 in
private lemma formula_7_10 (t e : ℕ) (ht : 0 < t) (he : 678550961669002734375 * t^10 < 2^e) :
    let w := fun x : ℕ => (Nat.digits 2 x).count 1
    w ((7 + 315*t*2^e).choose 10) + w (17419500 * t^3 - 1) + w (8883614250 * t^4) + w (712165111875 * t^5) =
      w (224 * t^1) +
      w (77112 * t^2) +
      w (105653140306875 * t^6 - 1) +
      w (22795026847031250 * t^7) +
      w (1641241932986250000 * t^8) +
      w (53853250926111328125 * t^9) +
      w (678550961669002734375 * t^10) + 3*e := by
  dsimp only
  have h1 : 224 * t^1 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h2 : 77112 * t^2 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h3 : 17419500 * t^3 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h4 : 8883614250 * t^4 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h5 : 712165111875 * t^5 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h6 : 105653140306875 * t^6 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h7 : 22795026847031250 * t^7 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h8 : 1641241932986250000 * t^8 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h9 : 53853250926111328125 * t^9 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have ha : 0 < 17419500 * t^3 := by positivity
  have hf : 0 < 105653140306875 * t^6 := by positivity
  have ht' : 315 ≤ 315*t*2^e :=
    le_trans (show 315 ≤ 315*t by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  let u := ((((678550961669002734375 * t^10 * 2^e +
      (53853250926111328125 * t^9)) * 2^e +
      (1641241932986250000 * t^8)) * 2^e +
      (22795026847031250 * t^7)) * 2^e +
      (105653140306875 * t^6 - 1))
  let m := ((((u * 2^e + (2^e-1-712165111875 * t^5))*2^e +
      (2^e-1-8883614250 * t^4))*2^e + (2^e-17419500 * t^3)) * 2^e + 77112 * t^2) * 2^e + 224 * t^1
  have hid : (7+315*t*2^e).choose 10 * 2^8 = m * 2^e := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 14175 by decide)
    rw [mul_comm _ (2^8), ← mul_assoc, show 14175 * 2^8 = Nat.factorial 10 by decide,
        ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_succ _ 9,
        Nat.descFactorial_succ _ 8,
        Nat.descFactorial_succ _ 7,
        Nat.descFactorial_succ _ 6,
        Nat.descFactorial_succ _ 5,
        Nat.descFactorial_succ _ 4,
        Nat.descFactorial_succ _ 3,
        Nat.descFactorial_succ _ 2,
        Nat.descFactorial_succ _ 1,
        Nat.descFactorial_succ _ 0, Nat.descFactorial_zero]
    dsimp only [m, u]
    zify [h3.le, show 1 ≤ 2^e by omega, show 8883614250 * t^4 ≤ 2^e-1 by omega,
      show 712165111875 * t^5 ≤ 2^e-1 by omega, hf, show 0 ≤ 7+315*t*2^e by omega,
      show 1 ≤ 7+315*t*2^e by omega,
      show 2 ≤ 7+315*t*2^e by omega,
      show 3 ≤ 7+315*t*2^e by omega,
      show 4 ≤ 7+315*t*2^e by omega,
      show 5 ≤ 7+315*t*2^e by omega,
      show 6 ≤ 7+315*t*2^e by omega,
      show 7 ≤ 7+315*t*2^e by omega,
      show 8 ≤ 7+315*t*2^e by omega,
      show 9 ≤ 7+315*t*2^e by omega]
    ring
  rw [← strip_shift ((7+315*t*2^e).choose 10) 8, hid, strip_shift]
  have hh := three_borrows u e _ _ _ ha h3.le h4 h5
  dsimp only [m, u] at hh ⊢
  rw [join_bits _ e (105653140306875 * t^6 - 1) (by omega),
    join_bits _ e _ h7,
    join_bits _ e _ h8,
    join_bits _ e _ h9] at hh
  rw [join_bits _ e _ h1, join_bits _ e _ h2]
  omega

set_option maxHeartbeats 1000000 in
private lemma formula_8_9 (t e : ℕ) (ht : 0 < t) (he : 10770650185222265625 * t^9 < 2^e) :
    let w := fun x : ℕ => (Nat.digits 2 x).count 1
    w ((8 + 315*t*2^e).choose 9) =
      w (4480 * t^1) +
      w (3835440 * t^2) +
      w (1302317100 * t^3) +
      w (233668921500 * t^4) +
      w (24558209825625 * t^5) +
      w (1563087555225000 * t^6) +
      w (59267069802281250 * t^7) +
      w (1230931449739687500 * t^8) +
      w (10770650185222265625 * t^9) := by
  dsimp only
  have h1 : 4480 * t^1 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h2 : 3835440 * t^2 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h3 : 1302317100 * t^3 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h4 : 233668921500 * t^4 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h5 : 24558209825625 * t^5 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h6 : 1563087555225000 * t^6 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h7 : 59267069802281250 * t^7 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h8 : 1230931449739687500 * t^8 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have ht' : 315 ≤ 315*t*2^e :=
    le_trans (show 315 ≤ 315*t by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  let u := ((((((((10770650185222265625 * t^9 * 2^e +
      (1230931449739687500 * t^8)) * 2^e +
      (59267069802281250 * t^7)) * 2^e +
      (1563087555225000 * t^6)) * 2^e +
      (24558209825625 * t^5)) * 2^e +
      (233668921500 * t^4)) * 2^e +
      (1302317100 * t^3)) * 2^e +
      (3835440 * t^2)) * 2^e +
      (4480 * t^1))
  let m := u
  have hid : (8+315*t*2^e).choose 9 * 2^7 = m * 2^e := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2835 by decide)
    rw [mul_comm _ (2^7), ← mul_assoc, show 2835 * 2^7 = Nat.factorial 9 by decide,
        ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_succ _ 8,
        Nat.descFactorial_succ _ 7,
        Nat.descFactorial_succ _ 6,
        Nat.descFactorial_succ _ 5,
        Nat.descFactorial_succ _ 4,
        Nat.descFactorial_succ _ 3,
        Nat.descFactorial_succ _ 2,
        Nat.descFactorial_succ _ 1,
        Nat.descFactorial_succ _ 0, Nat.descFactorial_zero]
    dsimp only [m, u]
    zify [show 0 ≤ 8+315*t*2^e by omega,
      show 1 ≤ 8+315*t*2^e by omega,
      show 2 ≤ 8+315*t*2^e by omega,
      show 3 ≤ 8+315*t*2^e by omega,
      show 4 ≤ 8+315*t*2^e by omega,
      show 5 ≤ 8+315*t*2^e by omega,
      show 6 ≤ 8+315*t*2^e by omega,
      show 7 ≤ 8+315*t*2^e by omega,
      show 8 ≤ 8+315*t*2^e by omega]
    ring
  rw [← strip_shift ((8+315*t*2^e).choose 9) 7, hid, strip_shift]
  dsimp only [m, u]
  rw [join_bits _ e _ h1,
    join_bits _ e _ h2,
    join_bits _ e _ h3,
    join_bits _ e _ h4,
    join_bits _ e _ h5,
    join_bits _ e _ h6,
    join_bits _ e _ h7,
    join_bits _ e _ h8]
  omega

set_option maxHeartbeats 1000000 in
private lemma formula_8_10 (t e : ℕ) (ht : 0 < t) (he : 678550961669002734375 * t^10 < 2^e) :
    let w := fun x : ℕ => (Nat.digits 2 x).count 1
    w ((8 + 315*t*2^e).choose 10) + w (896 * t^1 - 1) + w (484848 * t^2) + w (18830700 * t^3) =
      w (35312193000 * t^4 - 1) +
      w (9809500089375 * t^5) +
      w (1234549707969375 * t^6) +
      w (86621102018718750 * t^7) +
      w (3487639107595781250 * t^8) +
      w (75394551296555859375 * t^9) +
      w (678550961669002734375 * t^10) + 3*e := by
  dsimp only
  have h1 : 896 * t^1 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h2 : 484848 * t^2 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h3 : 18830700 * t^3 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h4 : 35312193000 * t^4 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h5 : 9809500089375 * t^5 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h6 : 1234549707969375 * t^6 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h7 : 86621102018718750 * t^7 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h8 : 3487639107595781250 * t^8 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have h9 : 75394551296555859375 * t^9 < 2^e := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) he
  have ha : 0 < 896 * t^1 := by positivity
  have hf : 0 < 35312193000 * t^4 := by positivity
  have ht' : 315 ≤ 315*t*2^e :=
    le_trans (show 315 ≤ 315*t by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  let u := ((((((678550961669002734375 * t^10 * 2^e +
      (75394551296555859375 * t^9)) * 2^e +
      (3487639107595781250 * t^8)) * 2^e +
      (86621102018718750 * t^7)) * 2^e +
      (1234549707969375 * t^6)) * 2^e +
      (9809500089375 * t^5)) * 2^e +
      (35312193000 * t^4 - 1))
  let m := ((u * 2^e + (2^e-1-18830700 * t^3))*2^e +
      (2^e-1-484848 * t^2))*2^e + (2^e-896 * t^1)
  have hid : (8+315*t*2^e).choose 10 * 2^8 = m * 2^e := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 14175 by decide)
    rw [mul_comm _ (2^8), ← mul_assoc, show 14175 * 2^8 = Nat.factorial 10 by decide,
        ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_succ _ 9,
        Nat.descFactorial_succ _ 8,
        Nat.descFactorial_succ _ 7,
        Nat.descFactorial_succ _ 6,
        Nat.descFactorial_succ _ 5,
        Nat.descFactorial_succ _ 4,
        Nat.descFactorial_succ _ 3,
        Nat.descFactorial_succ _ 2,
        Nat.descFactorial_succ _ 1,
        Nat.descFactorial_succ _ 0, Nat.descFactorial_zero]
    dsimp only [m, u]
    zify [h1.le, show 1 ≤ 2^e by omega, show 484848 * t^2 ≤ 2^e-1 by omega,
      show 18830700 * t^3 ≤ 2^e-1 by omega, hf, show 0 ≤ 8+315*t*2^e by omega,
      show 1 ≤ 8+315*t*2^e by omega,
      show 2 ≤ 8+315*t*2^e by omega,
      show 3 ≤ 8+315*t*2^e by omega,
      show 4 ≤ 8+315*t*2^e by omega,
      show 5 ≤ 8+315*t*2^e by omega,
      show 6 ≤ 8+315*t*2^e by omega,
      show 7 ≤ 8+315*t*2^e by omega,
      show 8 ≤ 8+315*t*2^e by omega,
      show 9 ≤ 8+315*t*2^e by omega]
    ring
  rw [← strip_shift ((8+315*t*2^e).choose 10) 8, hid, strip_shift]
  have hh := three_borrows u e _ _ _ ha h1.le h2 h3
  dsimp only [m, u] at hh ⊢
  rw [join_bits _ e (35312193000 * t^4 - 1) (by omega),
    join_bits _ e _ h5,
    join_bits _ e _ h6,
    join_bits _ e _ h7,
    join_bits _ e _ h8,
    join_bits _ e _ h9] at hh
  omega

/-- Above the common width, column ten gains three ones per extra shift.
Column nine gains three at seed seven and stays fixed at seed eight. -/
lemma slopes {a t s r : ℕ} (ha : a = 7 ∨ a = 8) (ht : 0 < t)
    (hs : 678550961669002734375 * t^10 < 2^s) :
    let w := fun e k : ℕ => (Nat.digits 2 ((a + 315*t*2^e).choose k)).count 1
    w (s+r) 9 = w s 9 + (8-a) * (3*r) ∧ w (s+r) 10 = w s 10 + 3*r := by
  have hs' : 10770650185222265625 * t^9 < 2^s := lt_of_le_of_lt
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))) hs
  have hsr : 2^s ≤ (2:ℕ)^(s+r) := Nat.pow_le_pow_right (by decide) (by omega)
  rcases ha with rfl | rfl
  · have h9 := formula_7_9 t s ht hs'
    have h9' := formula_7_9 t (s+r) ht (lt_of_lt_of_le hs' hsr)
    have h10 := formula_7_10 t s ht hs
    have h10' := formula_7_10 t (s+r) ht (lt_of_lt_of_le hs hsr)
    dsimp only at *
    constructor <;> omega
  · have h9 := formula_8_9 t s ht hs'
    have h9' := formula_8_9 t (s+r) ht (lt_of_lt_of_le hs' hsr)
    have h10 := formula_8_10 t s ht hs
    have h10' := formula_8_10 t (s+r) ht (lt_of_lt_of_le hs hsr)
    dsimp only at *
    constructor <;> omega

private lemma twice_choose (n : ℕ) :
    (Nat.digits 2 (n.choose 2)).count 1 = (Nat.digits 2 (n*(n-1))).count 1 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 2
  rw [Nat.descFactorial_succ _ 1, Nat.descFactorial_succ _ 0, Nat.descFactorial_zero,
    Nat.sub_zero, mul_one, mul_comm (n-1) n, show Nat.factorial 2 = 2^1 by decide,
    mul_comm (2^1) _] at h
  rw [h, strip_shift]

private lemma resolve_guard {e d : ℕ} (ha : 0 < d) (hb : 2*d-1 < 2^e)
    (hc : d*(d-1) < 2^e) :
    (Nat.digits 2 ((2^e+d).choose 2)).count 1 =
      2 + (Nat.digits 2 (d-1)).count 1 + (Nat.digits 2 (d.choose 2)).count 1 := by
  have hid : (2^e+d)*(2^e+d-1) = (1*2^e+(2*d-1))*2^e+d*(d-1) := by
    zify [show 1 ≤ 2^e+d by omega, show 1 ≤ 2*d by omega, ha]
    ring
  rw [twice_choose, twice_choose, hid, join_bits _ _ _ hc, join_bits _ _ _ hb,
    show 2*d-1 = (d-1)*2^1+1 by omega, join_bits _ 1 1 (by decide),
    show (Nat.digits 2 1).count 1 = 1 by rfl]
  omega

private lemma early {e d : ℕ} (hd : d < 2 ^ e) (h0 : OeisA249609.isEvil d = true)
    (h2 : if 0 < d ∧ 2*d-1 < 2^e ∧ d*(d-1) < 2^e then
      (Nat.digits 2 (d-1)).count 1 % 2 ≠ (Nat.digits 2 (d.choose 2)).count 1 % 2
    else OeisA249609.isEvil ((2^e+d).choose 2) = false)
    (h8 : ∀ k : ℕ, 3 ≤ k → k ≤ 8 → OeisA249609.isEvil ((2^e+d).choose k) = false) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 8 → OeisA249609.isEvil ((2^e+d).choose k) = false := by
  intro k hke hk
  by_cases hk3 : 3 ≤ k
  · exact h8 k hk3 hk
  rcases (show k=1 ∨ k=2 by omega) with rfl | rfl
  · have h := join_bits 1 e d hd
    rw [one_mul, show (Nat.digits 2 1).count 1 = 1 by rfl] at h
    rw [OeisA249609.isEvil, beq_iff_eq] at h0
    rw [Nat.choose_one_right, OeisA249609.isEvil, h]
    simp only [beq_eq_false_iff_ne]
    omega
  · split at h2
    · rename_i hh
      rw [OeisA249609.isEvil, resolve_guard hh.1 hh.2.1 hh.2.2]
      simp only [beq_eq_false_iff_ne]
      omega
    · exact h2
/-- Rows outside the two large-radix families. -/
def H1 : Prop :=
  ∀ n : ℕ, 18 ≤ n →
    (∀ k : ℕ, 1 ≤ k → k ≤ 8 → OeisA249609.isEvil (n.choose k) = false) →
    (∀ a t e : ℕ, a = 7 ∨ a = 8 → 0 < t →
      678550961669002734375 * t^10 < 2^e → n ≠ a + 315*t*2^e) →
    ∃ k : ℕ, 9 ≤ k ∧ k ≤ n/2 ∧ OeisA249609.isEvil (n.choose k) = true

/-- For each multiplier check the two initial weights just once.
Only the remaining parity of r can require a later column. -/
def H2 : Prop :=
  ∀ a t r : ℕ, a = 7 ∨ a = 8 → 0 < t →
    let s := Nat.log 2 (678550961669002734375 * t^10) + 1
    let n := a + 315*t*2^(s+r)
    let w := fun k : ℕ => (Nat.digits 2 ((a + 315*t*2^s).choose k)).count 1
    (w 9 + (8-a)*r) % 2 = 1 →
    (w 10 + r) % 2 = 1 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 8 → OeisA249609.isEvil (n.choose k) = false) →
    ∃ k : ℕ, 11 ≤ k ∧ k ≤ n/2 ∧ OeisA249609.isEvil (n.choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R2.H2 := by
  intro h1 h2 e d hd hn h0 hc h8
  have hlo := early hd h0 hc h8
  by_cases h : ∃ a t b : ℕ, (a = 7 ∨ a = 8) ∧ 0 < t ∧
      678550961669002734375 * t^10 < 2^b ∧ 2^e+d = a + 315*t*2^b
  · obtain ⟨a,t,b,ha,ht,hb,heq⟩ := h
    let s := Nat.log 2 (678550961669002734375 * t^10) + 1
    have hs : 678550961669002734375 * t^10 < 2^s :=
      Nat.lt_pow_succ_log_self (by decide) _
    have hsb : s ≤ b := Nat.log_lt_of_lt_pow (by positivity) hb
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hsb
    rw [heq] at hlo ⊢
    have hhalf : 10 ≤ (a + 315*t*2^(s+r))/2 := by
      have := Nat.le_mul_of_pos_right (315*t) (show 0 < 2^(s+r) by positivity)
      omega
    by_cases h9 : OeisA249609.isEvil ((a + 315*t*2^(s+r)).choose 9) = true
    · exact ⟨9, by decide, by omega, h9⟩
    by_cases h10 : OeisA249609.isEvil ((a + 315*t*2^(s+r)).choose 10) = true
    · exact ⟨10, by decide, hhalf, h10⟩
    simp only [OeisA249609.isEvil, beq_iff_eq] at h9 h10
    obtain ⟨h9s,h10s⟩ := slopes (r := r) ha ht hs
    dsimp only at h9s h10s
    have h9' : ((Nat.digits 2 ((a + 315*t*2^s).choose 9)).count 1 + (8-a)*r) % 2 = 1 := by
      rcases ha with rfl | rfl <;> omega
    have h10' : ((Nat.digits 2 ((a + 315*t*2^s).choose 10)).count 1 + r) % 2 = 1 := by
      omega
    obtain ⟨k,hk,hkn,hgood⟩ := h2 a t r ha ht h9' h10' hlo
    exact ⟨k, by omega, hkn, hgood⟩
  · refine h1 (2^e+d) hn hlo ?_
    intro a t b ha ht hb heq
    exact h ⟨a,t,b,ha,ht,hb,heq⟩

end OMA.R_OeisA249609_conjecture_R2_H2_R2
