import OMAReductions.R_OeisA185150_conjecture_R1_H2_R2

/-!
# Short-lag correlations for the sifted Jacobi sum

The open estimate is restricted to the negative-sum case. The interval contains
exactly N=2n integers. Use H=1024(log₂ n+1)² and the zero-padded window length
L=N+H−1. For d>0 only pairs whose two indices belong to the original interval
are counted. The correlation threshold keeps the diagonal contribution separate,
weights lag d by H−d, and retains the floor in T=n/log₂ n. The unconditional
finite van der Corput inequality is the second child.

Credit: @ihor-sokoliuk. The sift, cutoff, and target normalization come from
the parent reduction PR 261542.
-/
namespace OMA.R_OeisA185150_conjecture_R1_H2_R2_H2_R1
open Finset

/-- The unknown arithmetic bound for off-diagonal correlations. -/
def H1 : Prop := ∀ n : ℕ, 10^9+100 < n → ¬IsSquare n →
  let N := 2*n
  let H := 1024*(n.log2+1)^2
  let L : ℤ := (N+H-1 : ℕ)
  let T : ℤ := (n/n.log2 : ℕ)
  let a := fun j : ℕ =>
    let m := n^2+1+j
    if (n+1)^2 ≤ m.minFac^3 then jacobiSym (n:ℤ) m else 0
  (∑ j∈range N, a j) < 0 →
    200*L*(∑ i∈range (H-1), ((H:ℤ)-(i+1)) *
      ∑ j∈range (N-(i+1)), a j*a (j+(i+1))) ≤
      (H:ℤ)^2*T^2 - 100*L*H*∑ j∈range N, a j^2

/-- Finite van der Corput for every integer-valued sequence. -/
def H2 : Prop := ∀ N H : ℕ, 0<N → 0<H → ∀ a : ℕ→ℤ,
  ((H:ℤ)*∑ j∈range N,a j)^2 ≤ ((N+H-1:ℕ):ℤ) *
    ((H:ℤ)*(∑ j∈range N,a j^2) +
      2*∑ i∈range (H-1), ((H:ℤ)-(i+1)) *
        ∑ j∈range (N-(i+1)), a j*a (j+(i+1)))

theorem translate_sum {n : ℕ} (v : ℕ→ℤ) :
    (∑ m∈Ioo (n^2) ((n+1)^2),v m) = ∑ j∈range (2*n),v (n^2+1+j) := by
  have sets : Ioo (n^2) ((n+1)^2) = Ico (n^2+1) ((n+1)^2) := by
    ext x;simp
  rw [sets,sum_Ico_eq_sum_range]
  have len : (n+1)^2-(n^2+1)=2*n := by
    have eq : (n+1)^2=n^2+1+2*n := by ring
    omega
  rw [len]

theorem cross_bound {S T H L D C : ℤ} (hH : 0 < H) (hT : 0≤T)
    (vdc : (H*S)^2 ≤ L*(H*D+2*C))
    (est : 200*L*C ≤ H^2*T^2-100*L*H*D) : -T≤10*S := by
  have total : H^2*(10*S)^2 ≤ H^2*T^2 := calc
    _ = 100*(H*S)^2 := by ring
    _ ≤ 100*(L*(H*D+2*C)) := mul_le_mul_of_nonneg_left vdc (by norm_num)
    _ ≤ _ := by linarith only [est]
  have sq := le_of_mul_le_mul_left total (sq_pos_of_pos hH)
  by_contra! small
  nlinarith [mul_pos (show 0 < -T-10*S by omega) (show 0 < T-10*S by omega)]

theorem main : H1 → H2 → OMA.R_OeisA185150_conjecture_R1_H2_R2.H2 := by
  intro arith bound n big ns
  let N := 2*n
  let H := 1024*(n.log2+1)^2
  let v := fun m : ℕ => if (n+1)^2 ≤ m.minFac^3 then jacobiSym (n:ℤ) m else 0
  let a := fun j : ℕ => v (n^2+1+j)
  have hn : 0<N := by dsimp [N];omega
  have hh : 0<H := by dsimp [H];positivity
  have shifted := translate_sum (n := n) v
  rw [sum_filter]
  change -((n/n.log2:ℕ):ℤ) ≤ 10 * ∑ m∈Ioo (n^2) ((n+1)^2),v m
  rw [shifted]
  by_cases neg : (∑ j∈range N,a j)<0
  · exact cross_bound (by exact_mod_cast hh) (by positivity)
      (bound N H hn hh a) (arith n big ns neg)
  · change -((n/n.log2:ℕ):ℤ) ≤ 10*(∑ j∈range N,a j)
    have nonneg : (0:ℤ)≤(n/n.log2:ℕ) := by positivity
    omega

end OMA.R_OeisA185150_conjecture_R1_H2_R2_H2_R1
