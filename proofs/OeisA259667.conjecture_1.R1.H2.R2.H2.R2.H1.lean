import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R2

-- Credit: @ihor-sokoliuk
/-!
# Counts for a prefix-dependent ternary sieve

Equal low digits give equal test outcomes. Each parent residue in a complete
block has three candidate lifts, exactly two of which avoid the new digit.
-/

open Finset
open scoped Classical
open OMA.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R2.H1 := by
  intro f W r n hr p b k
  let P := fun t j : ℕ => W t j ∧ j % 3^r = p % 3^r
  have reduce {t x y : ℕ} (h : x % 3^t = y % 3^t) (i : ℕ) (hi : i ≤ t) :
      x % 3^i = y % 3^i := by
    have dv : 3^i ∣ (3:ℕ)^t := pow_dvd_pow 3 hi
    rw [← Nat.mod_mod_of_dvd x dv, ← Nat.mod_mod_of_dvd y dv, h]
  have same {t x y : ℕ} (h : x % 3^t = y % 3^t) : W t x ↔ W t y := by
    unfold W
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    have dig := reduce h (i+1) hi
    rw [pow_succ] at dig
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y,
      dig, reduce h i hi.le]
  have periodic (t : ℕ) (ht : r ≤ t) : Function.Periodic (P t) (3^t) := by
    intro j
    have h := Nat.add_mod_right j (3^t)
    exact propext (and_congr (same h) (by rw [reduce h r ht]))
  have lift (t : ℕ) (ht : r ≤ t) (x : ℕ) (hx : x < 3^t) (d : ℕ) (hd : d < 3) :
      P (t+1) (x + 3^t*d) ↔ P t x ∧ d ≠ f t x % 3 := by
    let y := x + 3^t*d
    have h : y % 3^t = x % 3^t := Nat.add_mul_mod_self_left x (3^t) d
    have test : W (t+1) y ↔ W t y ∧ y / 3^t % 3 ≠ f t (y % 3^t) % 3 := by
      constructor
      · exact fun hw => ⟨fun i hi => hw i (by omega), hw t (by omega)⟩
      · rintro ⟨hw, last⟩ i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
        · exact hw i lt
        exact last
    have dig : y / 3^t % 3 = d := by
      unfold y
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx,
        zero_add, Nat.mod_eq_of_lt hd]
    change W (t+1) y ∧ y % 3^r = p % 3^r ↔ _
    rw [test, same h, reduce h r ht, dig, h, Nat.mod_eq_of_lt hx]
    exact and_right_comm
  let R := fun t => ((range (3^t)).filter (P t)).card
  have initial : R r = if W r p then 1 else 0 := by
    have base : (range (3^r)).filter (P r) =
        if W r p then {p % 3^r} else ∅ := by
      ext j
      rw [mem_filter, mem_range]
      have hx := Nat.mod_lt p (show 0 < 3^r by positivity)
      by_cases eq : j = p % 3^r
      · have he : j % 3^r = p % 3^r := by simp [eq]
        unfold P
        rw [same he, he]
        by_cases hw : W r p <;> simp [hw, eq, hx]
      by_cases hj : j < 3^r
      · split <;> simp [P, hj, Nat.mod_eq_of_lt hj, eq]
      split <;> simp [hj, eq]
    unfold R
    rw [base]
    split <;> simp
  have twice (t : ℕ) (ht : r ≤ t) : R (t+1) = R t * 2 := by
    let F := fun s j => if P s j then 1 else (0 : ℕ)
    have sumR (s : ℕ) : R s = ∑ j ∈ range (3^s), F s j := by
      unfold R F
      rw [Finset.sum_boole, Nat.cast_id]
    rw [sumR, sumR, show (3:ℕ)^(t+1) = 3^t + 3^t + 3^t by rw [pow_succ]; omega,
      sum_range_add, sum_range_add, ← sum_add_distrib, ← sum_add_distrib, sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [mem_range] at hx
    have l0 := lift t ht x hx 0 (by decide)
    have l1 := lift t ht x hx 1 (by decide)
    have l2 := lift t ht x hx 2 (by decide)
    simp only [mul_zero, add_zero] at l0
    simp only [mul_one, add_comm x] at l1
    rw [mul_two, add_comm x] at l2
    unfold F
    simp only [l0, l1, l2]
    have hd := Nat.mod_lt (f t x) (by decide : 0 < 3)
    interval_cases h : f t x % 3 <;> by_cases hp : P t x <;> simp [hp]
  have exactR : R n = if W r p then 2^(n-r) else 0 := by
    induction n, hr using Nat.le_induction with
    | base => simpa using initial
    | succ t ht ih =>
      rw [twice t ht, ih, show t+1-r = (t-r)+1 by omega, pow_succ]
      split <;> simp
  have block (a : ℕ) : ((Ico a (a + 3^n)).filter (P n)).card = R n := by
    rw [Nat.filter_Ico_card_eq_of_periodic a _ _ (periodic n hr),
      Nat.count_eq_card_filter_range]
  change ((Ico b (b + k * 3^n)).filter (P n)).card = _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul k (3^n), ← Nat.add_assoc, split_count (P n)
      (Nat.le_add_right _ _) (Nat.le_add_right _ _), ih, block, exactR]
    split <;> simp [Nat.succ_mul]
