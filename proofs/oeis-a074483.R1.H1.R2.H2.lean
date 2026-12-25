import OMAReductions.R_oeis_a074483_R1_H1_R2

/-!
# Finite collision of lag states

The team note on periodic quotient jumps used an infinite binary expansion.
Here the bound at a single terminal time gives an exact finite substitute.
-/
-- Credit: @ihor-sokoliuk

theorem OMA.solution : OMA.R_oeis_a074483_R1_H1_R2.H2 := by
  intro p L c h hp bits step hlo hhi
  have terminal : 0 ≤ h (2*p) ∧ h (2*p) ≤ p := by
    have grow (j : ℕ) (hj : j ≤ L) :
        (h (2*p) < 0 → h (2*p+j) ≤ -(2:ℤ)^j) ∧
        ((p:ℤ) < h (2*p) → p + (2:ℤ)^j ≤ h (2*p+j)) := by
      induction j with
      | zero => simp only [Nat.add_zero, pow_zero]; omega
      | succ j ih =>
        obtain ⟨u,v⟩ := ih (by omega)
        rw [← Nat.add_assoc, step _ (by omega), pow_succ]
        rcases bits (2*p+j) (by omega) with e | e <;> rw [e] <;>
          simp only [mul_zero, mul_one] <;> omega
    have := grow L le_rfl
    omega
  -- All earlier states share a half-open interval. This excludes an
  -- ambiguity between successor states 0 and p, even at the last step.
  have box (i : ℕ) (hi : i ≤ 2*p) :
      0 ≤ h i ∧ h i ≤ p ∧ (0 < h (2*p) → 0 < h i) ∧
      (h (2*p) < p → h i < p) := by
    induction hi using Nat.decreasingInduction with
    | self => omega
    | of_succ i hi ih =>
      rw [step i (by omega)] at ih
      rcases bits i (by omega) with e | e <;> rw [e] at ih <;>
        simp only [mul_zero, mul_one] at ih <;> omega
  have next (i j : ℕ) (hi : i < 2*p) (hj : j < 2*p) (hh : h i = h j) :
      c i = c j ∧ h (i+1) = h (j+1) := by
    have u := box (i+1) hi
    have v := box (j+1) hj
    have si := step i (by omega)
    have sj := step j (by omega)
    rcases bits i (by omega) with e | e <;>
      rcases bits j (by omega) with f | f <;>
      simp only [e,f,mul_zero,mul_one] at si sj <;> omega
  by_contra bad
  have different (a d : ℕ) (ha : a < p) (hd : 0 < d) (hd' : d < p)
      (had : a+d ≤ p) : h a ≠ h (a+d) := by
    intro eq
    apply bad
    refine ⟨a,d,ha,hd,hd',?_⟩
    intro s hs
    have same : h (a+s) = h (a+d+s) := by
      induction s with
      | zero => exact eq
      | succ s ih =>
        exact (next _ _ (by omega) (by omega) (ih (by omega))).2
    exact (next _ _ (by omega) (by omega) same).1
  have interior (i : ℕ) (hi : i < p) : 0 < h i ∧ h i < p := by
    have ne := different i 1 hi (by decide) hp hi
    have u := box i (by omega)
    have v := box (i+1) (by omega)
    have si := step i (by omega)
    rcases bits i (by omega) with e | e <;>
      simp only [e,mul_zero,mul_one] at si <;> omega
  let f : Fin p → Fin (p-1) := fun i =>
    ⟨(h i.val).toNat - 1, by have := interior i.val i.isLt; omega⟩
  have inj : Function.Injective f := by
    intro i j hij
    have hit := congrArg Fin.val hij
    dsimp [f] at hit
    have u := interior i.val i.isLt
    have v := interior j.val j.isLt
    have eq : h i.val = h j.val := by omega
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt | e | gt
    · have ne := different i.val (j.val-i.val) i.isLt (by omega) (by omega) (by omega)
      rw [Nat.add_sub_of_le lt.le] at ne
      exact (ne eq).elim
    · exact e
    · have ne := different j.val (i.val-j.val) j.isLt (by omega) (by omega) (by omega)
      rw [Nat.add_sub_of_le gt.le] at ne
      exact (ne eq.symm).elim
  have card := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin, Fintype.card_fin] at card
  omega

