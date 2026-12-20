import OMAReductions.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2_H1_R1_H2_R1

/-!
# Reconstructing the last prime power

Credit: @ihor-sokoliuk

Write D = A-B. Removing the last summand gives
D r^e + c = B (1 + ... + r^(e-1)). For e ≥ 2 the right hand
side exceeds B r^(e-1) + c. Multiplication by r−1 also gives the
opposite strict bound rD < A and the exact power.
-/

namespace PrimePowerCompletion

lemma geom_pos (r e : ℕ) (he : 0 < e) :
    1 ≤ ∑ i ∈ Finset.range e, r^i := by
  simpa using Finset.single_le_sum (f := fun i => r^i)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr he)

lemma deficit {A B c r e : ℕ} (hc : c < B) (he : 0 < e)
    (eq : A * r^e + c = B * (∑ i ∈ Finset.range (e+1), r^i)) :
    0 < A-B ∧ (A-B) * r^e + c = B * (∑ i ∈ Finset.range e, r^i) := by
  rw [geom_sum_succ',mul_add] at eq
  have low := Nat.mul_le_mul_left B (geom_pos r e he)
  rw [mul_one] at low
  have lt : B < A := by
    by_contra! bad
    have := Nat.mul_le_mul_right (r^e) bad
    omega
  exact ⟨by omega, by rw [Nat.sub_mul]; omega⟩

lemma telescope {D B c r e : ℕ} (hc : c < B) (hr : 1 < r)
    (eq : D * r^e + c = B * (∑ i ∈ Finset.range e, r^i)) :
    r * D < B + D ∧ (B + D - r * D) * r^e = B + c*(r-1) := by
  have geom : (∑ i ∈ Finset.range e, r^i) * (r-1) + 1 = r^e := by
    simpa only [Nat.sub_add_cancel hr.le] using geom_sum_mul_add (r-1) e
  have key : r*D*r^e + (B + c*(r-1)) = (B+D)*r^e := by
    calc
      _ = (D*r^e+c)*(r-1)+B+D*r^e := by
        have t : (r-1+1)*D*r^e = r*D*r^e := by rw [Nat.sub_add_cancel hr.le]
        rw [← t]
        ring
      _ = B*((∑ i ∈ Finset.range e, r^i)*(r-1)+1)+D*r^e := by rw [eq]; ring
      _ = _ := by rw [geom]; ring
  have lt : r*D < B+D := by
    by_contra! bad
    have := Nat.mul_le_mul_right (r^e) bad
    omega
  exact ⟨lt, by rw [Nat.sub_mul]; omega⟩

lemma repeated {D B c r e : ℕ} (hc : c < B) (he : 2 ≤ e)
    (eq : D * r^e + c = B * (∑ i ∈ Finset.range e, r^i)) :
    B < r * D := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  rw [geom_sum_succ',mul_add,pow_succ',← mul_assoc,mul_comm D r] at eq
  have low := Nat.mul_le_mul_left B (geom_pos r j (by omega))
  rw [mul_one] at low
  by_contra! bad
  have := Nat.mul_le_mul_right (r^j) bad
  omega

lemma candidate {D B r : ℕ} (hd : 0 < D) (hr : 1 < r)
    (lo : B < r*D) (hi : r*D < B+D) : r = B/D + 1 := by
  have left : B/D < r := (Nat.div_lt_iff_lt_mul hd).mpr lo
  have right : r-1 ≤ B/D := (Nat.le_div_iff_mul_le hd).mpr (by
    rw [Nat.sub_mul,one_mul]
    omega)
  omega

end PrimePowerCompletion

theorem OMA.solution : OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2_H1_R1_H2_R1.H3 := by
  intro A B c r e hc hr he eq
  dsimp only
  obtain ⟨hd,h⟩ := PrimePowerCompletion.deficit hc he eq
  obtain ⟨lt,exactPow⟩ := PrimePowerCompletion.telescope hc hr h
  rw [Nat.add_sub_of_le (show B ≤ A by omega)] at lt exactPow
  refine ⟨hd,lt,?_,?_⟩
  · intro one
    subst e
    simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at h
    rw [mul_comm (A-B)] at h
    refine ⟨h,?_⟩
    rw [show B-c = r*(A-B) by omega, Nat.mul_div_cancel _ hd]
  · intro two
    have lo := PrimePowerCompletion.repeated hc two h
    have ratio : (B+c*(r-1))/(A-r*(A-B)) = r^e := by
      rw [← exactPow, Nat.mul_div_cancel_left _ (show 0 < A-r*(A-B) by omega)]
    exact ⟨lo,PrimePowerCompletion.candidate hd hr lo (by omega),exactPow,ratio,
      by rw [ratio,Nat.log_pow hr]⟩

