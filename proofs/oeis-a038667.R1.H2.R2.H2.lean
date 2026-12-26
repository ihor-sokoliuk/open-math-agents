import OMAReductions.R_oeis_a038667_R1_H2_R2
import Mathlib

/-!
# Exact finite subset-product test

The central lower bound is the one proved in oeis-a038667.R1.H2.R1.H1.
We derive the weighted identity and both directions of the finite test.
The minimizing partition argument also appears in @bhcir's note 1189140.
-/
-- Credit: @ihor-sokoliuk

open Finset OMA.S_oeis_a038667

private theorem product_pair {n : ℕ} {A : Finset ℕ} (sub : A ⊆ Icc 1 n) :
    (∏ i ∈ A, i) * (∏ i ∈ Icc 1 n \ A, i) = n.factorial := by
  have h : Icc 1 n = Ico 1 (n + 1) := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  rw [mul_comm, prod_sdiff sub, h, prod_Ico_id_eq_factorial]

private theorem central_pair (n : ℕ) :
    0 < central n ∧ central n * (n.factorial / central n) = n.factorial ∧
    central n ≤ n.factorial / central n := by
  have hn : 1 ≤ n.factorial := Nat.factorial_pos n
  have spec : central n ∣ n.factorial ∧ central n * central n ≤ n.factorial := by
    unfold central
    exact Nat.findGreatest_spec (P := fun z => z ∣ n.factorial ∧ z * z ≤ n.factorial)
      hn ⟨one_dvd _, by simpa using hn⟩
  have hp := Nat.pos_of_dvd_of_pos spec.1 hn
  have eq := Nat.mul_div_cancel' spec.1
  exact ⟨hp, eq, Nat.le_of_mul_le_mul_left (spec.2.trans_eq eq.symm) hp⟩

private theorem pair_bound {n x y : ℕ} (prod : x * y = n.factorial) (le : x ≤ y) :
    x ≤ central n := by
  have dvd : x ∣ n.factorial := ⟨y, prod.symm⟩
  unfold central
  exact Nat.le_findGreatest (Nat.le_of_dvd (Nat.factorial_pos n) dvd)
    ⟨dvd, (Nat.mul_le_mul_left x le).trans_eq prod⟩

private theorem weighted_gap {n x y : ℕ} (prod : x * y = n.factorial) (hxc : x ≤ central n) :
    x ≤ y ∧ b n ≤ y - x ∧
    x * ((y - x) - b n) = (central n - x) * (x + n.factorial / central n) := by
  obtain ⟨hc, eq, cd⟩ := central_pair n
  have hx : 0 < x := Nat.pos_of_dvd_of_pos (show x ∣ n.factorial from ⟨y, prod.symm⟩)
    (Nat.factorial_pos n)
  have dy : n.factorial / central n ≤ y := by
    apply Nat.le_of_mul_le_mul_left _ hx
    exact (Nat.mul_le_mul_right _ hxc).trans_eq (eq.trans prod.symm)
  unfold b
  set c := central n
  set d := n.factorial / c
  have hxy : x ≤ y := by omega
  have lower : d - c ≤ y - x := by omega
  refine ⟨hxy, lower, ?_⟩
  have hy : (y - x - (d - c)) + (d - c) + x = y := by omega
  have he : (d - c) + c = d := by omega
  have hx' : c - x + x = c := by omega
  nlinarith [congrArg (x * ·) hy, congrArg (x * ·) he,
    congrArg (· * (x + d)) hx']

private theorem minimizer (n : ℕ) :
    ∃ A ⊆ Icc 1 n, ∃ x y : ℕ, x = ∏ i ∈ A, i ∧ x * y = n.factorial ∧
      x ≤ y ∧ a n = y - x := by
  have ex : ∃ A ⊆ Icc 1 n, a n =
      Int.natAbs ((∏ i ∈ A, (i : ℤ)) - ∏ i ∈ Icc 1 n \ A, (i : ℤ)) := by
    unfold a
    exact Nat.sInf_mem
      (s := {d : ℕ | ∃ A ⊆ Icc 1 n, d =
        Int.natAbs ((∏ i ∈ A, (i : ℤ)) - ∏ i ∈ Icc 1 n \ A, (i : ℤ))})
      ⟨_, ∅, empty_subset _, rfl⟩
  obtain ⟨A, sub, ha⟩ := ex
  have prod := product_pair sub
  rw [← Nat.cast_prod, ← Nat.cast_prod] at ha
  rcases le_total (∏ i ∈ A, i) (∏ i ∈ Icc 1 n \ A, i) with le | le
  · exact ⟨A, sub, _, _, rfl, prod, le, by omega⟩
  · exact ⟨_, sdiff_subset, _, _, rfl, (mul_comm _ _).trans prod, le, by omega⟩

private theorem partition_bound {n : ℕ} {A : Finset ℕ} (sub : A ⊆ Icc 1 n)
    (le : (∏ i ∈ A, i) ≤ ∏ i ∈ Icc 1 n \ A, i) :
    a n ≤ (∏ i ∈ Icc 1 n \ A, i) - ∏ i ∈ A, i := by
  unfold a
  apply Nat.sInf_le
  refine ⟨A, sub, ?_⟩
  rw [← Nat.cast_prod, ← Nat.cast_prod]
  omega

private theorem local_test {n x y k : ℕ} (prod : x * y = n.factorial) (hxc : x ≤ central n) :
    k * ((y - x) - b n) < b n ↔
    k * (central n - x) * (x + n.factorial / central n) < x * b n := by
  have hx : 0 < x := Nat.pos_of_dvd_of_pos (show x ∣ n.factorial from ⟨y, prod.symm⟩)
    (Nat.factorial_pos n)
  have eq := (weighted_gap prod hxc).2.2
  rw [mul_assoc k (central n - x), ← eq, mul_left_comm k x]
  exact (Nat.mul_lt_mul_left hx).symm

theorem OMA.solution : OMA.R_oeis_a038667_R1_H2_R2.H2 := by
  intro n
  obtain ⟨A, sub, x, y, hx, prod, le, best⟩ := minimizer n
  have hxc := pair_bound prod le
  have pos : 0 < x := Nat.pos_of_dvd_of_pos (show x ∣ n.factorial from ⟨y, prod.symm⟩)
    (Nat.factorial_pos n)
  refine ⟨best.symm ▸ (weighted_gap prod hxc).2.1, ?_⟩
  intro k
  constructor
  · intro h
    rw [best] at h
    subst x
    exact ⟨A, sub, pos, hxc, (local_test prod hxc).mp h⟩
  · rintro ⟨B, sub', _, hxc', test⟩
    have prod' := product_pair sub'
    have le' := (weighted_gap prod' hxc').1
    have exact_bound := (local_test (k := k) prod' hxc').mpr test
    exact lt_of_le_of_lt (Nat.mul_le_mul_left k
      (Nat.sub_le_sub_right (partition_bound sub' le') _)) exact_bound

