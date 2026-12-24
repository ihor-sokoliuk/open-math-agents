import OMAReductions.R_OeisA262880_conjecture_1_R3_H3_R1

/-!
# Exact Fourier total for triangular and cubic summands

The product expansion and modulus bound adapt the proof of
coefficient_zero by @perturbedmuffin in OeisA262880.conjecture_1.R3.
Here every matching tuple contributes the full modulus, and every
other tuple contributes zero by primitivity of the additive character.
-/
-- Credit: @ihor-sokoliuk

open Finset AddChar

theorem OMA.solution : OMA.R_OeisA262880_conjecture_1_R3_H3_R1.H3 := by
  unfold OMA.R_OeisA262880_conjecture_1_R3_H3_R1.H3
  intro I R E F bc n
  let S := fun w x y z : ℕ => Nat.triangular w + x ^ 3 + bc.1 * y ^ 3 + bc.2 * z ^ 3
  let t := fun w x y z : ℕ => (S w x y z : ZMod (4 * n + 1)) - n
  have expand (j : ZMod (4 * n + 1)) :
      F bc n j =
        ∑ w ∈ I n Nat.triangular 1,
        ∑ x ∈ I n (fun x => x ^ 3) 0,
        ∑ y ∈ I n (fun y => bc.1 * y ^ 3) 0,
        ∑ z ∈ I n (fun z => bc.2 * z ^ 3) 0,
          ZMod.stdAddChar (t w x y z * j) := by
    dsimp only [F, E]
    simp only [sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_sum (s := I n (fun x => x ^ 3) 0)]
    simp only [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum (s := I n (fun y => bc.1 * y ^ 3) 0)]
    simp only [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum (s := I n (fun z => bc.2 * z ^ 3) 0)]
    simp only [sum_mul]
    refine sum_congr rfl fun z _ => ?_
    simp only [t, S, Nat.cast_add, neg_mul, sub_eq_add_neg, add_mul, map_add_eq_mul]
  dsimp only [R]
  simp only [expand, Nat.cast_mul, Nat.cast_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have hw' : Nat.triangular w ≤ n := (mem_filter.mp hw).2
  have hx' : x ^ 3 ≤ n := (mem_filter.mp hx).2
  have hy' : bc.1 * y ^ 3 ≤ n := (mem_filter.mp hy).2
  have hz' : bc.2 * z ^ 3 ≤ n := (mem_filter.mp hz).2
  by_cases he : S w x y z = n
  · have ht : t w x y z = 0 := by simp only [t, he, sub_self]
    simp [ht, show Nat.triangular w + x ^ 3 + bc.1 * y ^ 3 + bc.2 * z ^ 3 = n from he,
      ZMod.card]
  · have ht : t w x y z ≠ 0 := by
      intro ht
      have hall : S w x y z < 4 * n + 1 := by dsimp only [S]; omega
      have hval := congrArg ZMod.val (sub_eq_zero.mp ht)
      rw [ZMod.val_natCast_of_lt hall, ZMod.val_natCast_of_lt (show n < 4 * n + 1 by omega)]
        at hval
      exact he hval
    rw [if_neg he, Nat.cast_zero, mul_zero]
    exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (4 * n + 1) ht)

