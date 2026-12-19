import OMAReductions.R_Erdos233_erdos_233_R2_H2_R1
import Mathlib

-- Step Erdos233.erdos_233.R2.H2.R1.H1
-- Credit: @ihor-sokoliuk

/-!
Chebyshev's lower bound for the prime counting function at x = 16 N L
implies that the prime of zero-based index N lies at or below x.
Here L is the floor of the base-two logarithm of N.
-/

private lemma endpoint_exponent (N : ℕ) (hN : 2 ≤ N) :
    16*N*Nat.log 2 N < 2^(8*Nat.log 2 N) := by
  let L := Nat.log 2 N
  have hL : 0 < L :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : N ≠ 0)).mpr (by omega)
  have h : N < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) N
  have h' : L < 2^(L+1) := (Nat.log_le_self 2 N).trans_lt h
  calc
    _ < 16 * 2^(L+1) * 2^(L+1) := Nat.mul_lt_mul_of_le_of_lt
      (Nat.mul_le_mul_left 16 h.le) h' (by positivity)
    _ = 2^(4+(L+1)+(L+1)) := by rw [pow_add _ (4+(L+1)), pow_add _ 4]; rfl
    _ ≤ 2^(8*L) := Nat.pow_le_pow_right (by decide) (by omega)

theorem OMA.solution : OMA.R_Erdos233_erdos_233_R2_H2_R1.H1 := by
  intro N hN
  let L := Nat.log 2 N
  let x := 16*N*L
  have hL : 0 < L :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : N ≠ 0)).mpr (by omega)
  have hx : 1 < x := by
    have hn : 0 < N*L := by positivity
    unfold x
    rw [mul_assoc]
    omega
  have hu : x+1 ≤ 2^(8*L) := endpoint_exponent N hN
  by_contra! h
  have hpi : Nat.primeCounting x ≤ N := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    exact (Nat.monotone_primeCounting' (show x+1 ≤ Nat.nth Nat.Prime N from h)).trans
      (Nat.primeCounting'_nth_eq N).le
  have hx' : 1 < (x:ℝ) := by exact_mod_cast hx
  have hbound := (Chebyshev.pi_ge x).trans
    (show (Nat.primeCounting x:ℝ) ≤ (N:ℝ) by exact_mod_cast hpi)
  rw [div_le_iff₀ (Real.log_pos hx')] at hbound
  have hlo : Real.log (x:ℝ) ≤ Real.log ((x:ℝ)+1) := Real.log_le_log (by positivity) (by linarith)
  have hhi := Real.log_le_log (by positivity : 0 < (x:ℝ)+1)
    (show (x:ℝ)+1 ≤ 2^(8*L) by exact_mod_cast hu)
  rw [Real.log_pow] at hhi
  push_cast at hhi
  have hl := mul_le_mul_of_nonneg_left (hlo.trans hhi) (Nat.cast_nonneg (α:=ℝ) N)
  have hdiff : 0 < ((N:ℝ)-1)*L*Real.log 2 := by
    have hN' : 2 ≤ (N:ℝ) := by exact_mod_cast hN
    exact mul_pos (mul_pos (by linarith) (by positivity)) (Real.log_pos (by norm_num))
  have he : (x:ℝ) = 16*N*L := by unfold x; push_cast; rfl
  rw [he] at hbound hhi hl
  linarith
