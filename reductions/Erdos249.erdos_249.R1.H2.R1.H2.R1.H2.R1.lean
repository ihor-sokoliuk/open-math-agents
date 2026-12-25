import OMAReductions.R_Erdos249_erdos_249_R1_H2_R1_H2_R1

/-!
# Replacing upper-half totient residues by an integer recurrence

Write P(k) for the full weighted prefix through 2k. The parent's split
identifies its low k bits with the required block. On an upper-half tail
the positive complement D of the residue satisfies an exact recurrence.
Consequently qP(k)+D(k) quadruples. Conversely this identity forces the
correct residues eventually, even without specifying the initial error.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_Erdos249_erdos_249_R1_H2_R1_H2_R1_H2_R1

open scoped Nat
open Finset

/-- Exclude positive integral tails in a linear envelope. -/
def H1 : Prop := ∀ q : ℕ, 3 ≤ q → ∀ (D : ℕ → ℕ) (N : ℕ),
    (∀ k ≥ N, 0 < D k ∧ 9 * D k ≤ q * (15*k+8) ∧
      D (k+1) + q * (2 * φ (2*k+1) + φ (2*k+2)) = 4 * D k) → False

/-- The recurrence and a dyadic bound already force the linear envelope. -/
def H2 : Prop := ∀ (q N : ℕ) (D : ℕ → ℕ), 1 ≤ N →
    (∀ k ≥ N, D k ≤ 2^k ∧
      D (k+1) + q * (2 * φ (2*k+1) + φ (2*k+2)) = 4 * D k) →
    ∀ k ≥ N, 9 * D k ≤ q * (15*k+8)

/-- The prefix split is adapted from the parent reduction. Using the
full prefix also gives an exact step without a dropped leading term. -/
theorem overlap (q : ℕ) :
  let P := fun k : ℕ => q * (∑ i ∈ range (2*k+1), φ i * 2^(2*k-i))
  let B := fun k : ℕ => q * (∑ i ∈ range k, φ (k+1+i) * 2^(k-1-i))
  (∀ k, P k % 2^k = B k % 2^k) ∧
  (∀ k, P (k+1) = 4 * P k + q * (2 * φ (2*k+1) + φ (2*k+2))) := by
  let F (m : ℕ) := ∑ i ∈ range (m+1), φ i * 2^(m-i)
  have step (m : ℕ) : F (m+1) = 2 * F m + φ (m+1) := by
    unfold F
    rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show m+1-i = m-i+1 by omega, pow_succ]
    ring
  constructor
  · intro k
    have split : F (2*k) = F k * 2^k +
        (∑ i ∈ range k, φ (k+1+i) * 2^(k-1-i)) := by
      unfold F
      rw [show 2*k+1 = k+1+k by omega, sum_range_add, sum_mul]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        have := mem_range.mp hi
        rw [mul_assoc, ← pow_add, show 2*k-i = k-i+k by omega]
      · refine sum_congr rfl fun i _ => ?_
        rw [show 2*k-(k+1+i) = k-1-i by omega]
    change (q * F (2*k)) % 2^k = _
    rw [split, mul_add, ← mul_assoc q, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
  · intro k
    change q * F (2*(k+1)) = 4 * (q * F (2*k)) + _
    rw [show 2*(k+1) = 2*k+1+1 by omega, step, step]
    ring

theorem growth (q : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ k ≥ N, q * (30*k+16) < 2^k := by
  have sq (k : ℕ) (hk : 4 ≤ k) : k*k ≤ 2^k := by
    induction hk with
    | refl => decide
    | @step m hk ih =>
      have b : 4 ≤ m := hk
      rw [Nat.succ_eq_add_one, pow_succ]
      nlinarith [Nat.mul_le_mul_right m b]
  refine ⟨46*q+4, by omega, ?_⟩
  intro k hk
  calc
    _ ≤ 46*q*k := by nlinarith
    _ < k*k := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ ≤ _ := sq k (by omega)

theorem multiple (x m : ℕ) (hm : 0 < m) : m ∣ x + (m - x % m) := by
  refine ⟨x/m+1, ?_⟩
  have := Nat.mod_lt x hm
  have := Nat.mod_add_div x m
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem unique_complement {m x d : ℕ} (hd : 0 < d) (hm : d ≤ m)
    (h : m ∣ x + d) : d = m - x % m := by
  have hc : x ≡ m-d [MOD m] := by
    apply Nat.ModEq.add_right_cancel' d
    rw [Nat.sub_add_cancel hm]
    exact (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
  rw [Nat.ModEq, Nat.mod_eq_of_lt (show m-d < m by omega)] at hc
  omega

theorem exact_step {x y c m : ℕ} (hc : c < m) (hy : y = 4*x+c)
    (a : m ≤ 2*(x%m)) (b : 2*m ≤ 2*(y%(2*m))) :
    (2*m - y%(2*m)) + c = 4 * (m-x%m) := by
  have lo := Nat.mod_lt x (show 0 < m by omega)
  have hi := Nat.mod_lt y (show 0 < 2*m by omega)
  have h1 : 2*m ∣ 4*x + ((2*m-y%(2*m))+c) := by
    rw [show 4*x + ((2*m-y%(2*m))+c) = y + (2*m-y%(2*m)) by omega]
    exact multiple y _ (by omega)
  have h2 : 2*m ∣ 4*x + 4*(m-x%m) := by
    rw [← mul_add]
    exact Nat.mul_dvd_mul (by decide : 2 ∣ 4) (multiple x m (by omega))
  exact (unique_complement (by omega) (by omega) h1).trans
    (unique_complement (by omega) (by omega) h2).symm

theorem main : H1 → H2 → OMA.R_Erdos249_erdos_249_R1_H2_R1_H2_R1.H2 := by
  intro exclude barrier q hq M
  by_contra no
  let P := fun k : ℕ => q * (∑ i ∈ range (2*k+1), φ i * 2^(2*k-i))
  let B := fun k : ℕ => q * (∑ i ∈ range k, φ (k+1+i) * 2^(k-1-i))
  let D := fun k : ℕ => 2^k - P k % 2^k
  obtain ⟨bits,step⟩ := overlap q
  change ∀ k, P k % 2^k = B k % 2^k at bits
  change ∀ k, P (k+1) = 4 * P k + q * (2 * φ (2*k+1) + φ (2*k+2)) at step
  have upper (k : ℕ) (hk : M ≤ k) : 2^k ≤ 2*(P k % 2^k) := by
    rw [bits]
    exact le_of_not_gt (fun h => no ⟨k,hk,h⟩)
  obtain ⟨N,hN,large⟩ := growth q
  have recD (k : ℕ) (hk : max M N ≤ k) :
      D (k+1) + q * (2 * φ (2*k+1) + φ (2*k+2)) = 4 * D k := by
    have c : q * (2 * φ (2*k+1) + φ (2*k+2)) < 2^k := by
      apply lt_of_le_of_lt _ (large k (by omega))
      apply Nat.mul_le_mul_left
      have a := Nat.totient_le (2*k+1)
      have b := Nat.totient_le (2*k+2)
      omega
    have b := upper (k+1) (by omega)
    dsimp only [D]
    rw [pow_succ'] at b ⊢
    exact exact_step c (step k) (upper k (by omega)) b
  have bound := barrier q (max M N) D (by omega)
    (fun k hk => ⟨Nat.sub_le _ _, recD k hk⟩)
  apply exclude q hq D (max M N)
  intro k hk
  exact ⟨Nat.sub_pos_of_lt (Nat.mod_lt (P k) (by positivity)), bound k hk, recD k hk⟩

/-- After k steps starting from k, the factor 4^k has absorbed the
entire later modulus 2^(2k), whatever the starting value was. -/
theorem absorption (A : ℕ → ℕ) (N : ℕ) (h : ∀ k ≥ N, A (k+1) = 4*A k) :
    ∀ k ≥ 2*N, 2^k ∣ A k := by
  have iterate (i : ℕ) : A (N+i) = 4^i * A N := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc, h _ (by omega), ih, pow_succ']
      ring
  intro k hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ k by omega)
  rw [iterate]
  apply dvd_mul_of_dvd_left
  change 2^(N+i) ∣ (2^2)^i
  rw [← pow_mul]
  exact Nat.pow_dvd_pow 2 (by omega)

/-- Conversely, any such integer sequence eventually gives the true
complements. No initial congruence on its values is needed. -/
theorem necessary (blocks : OMA.R_Erdos249_erdos_249_R1_H2_R1_H2_R1.H2) : H1 := by
  intro q hq D N tail
  let P := fun k : ℕ => q * (∑ i ∈ range (2*k+1), φ i * 2^(2*k-i))
  let B := fun k : ℕ => q * (∑ i ∈ range k, φ (k+1+i) * 2^(k-1-i))
  obtain ⟨bits,step⟩ := overlap q
  change ∀ k, P k % 2^k = B k % 2^k at bits
  change ∀ k, P (k+1) = 4 * P k + q * (2 * φ (2*k+1) + φ (2*k+2)) at step
  have div := absorption (fun k => P k + D k) N (by
    intro k hk
    have hd := (tail k hk).2.2
    rw [step]
    omega)
  obtain ⟨L,_,large⟩ := growth q
  obtain ⟨k,hk,low⟩ := blocks q hq (max (2*N) L)
  change 2 * (B k % 2^k) < 2^k at low
  rw [← bits] at low
  obtain ⟨pos,small,_⟩ := tail k (by omega)
  have bound : 2 * (q * (15*k+8)) < 2^k := by
    rw [show 2 * (q * (15*k+8)) = q * (30*k+16) by ring]
    exact large k (by omega)
  have eq : D k = 2^k - P k % 2^k :=
    unique_complement pos (by omega) (div k (by omega))
  omega

end OMA.R_Erdos249_erdos_249_R1_H2_R1_H2_R1_H2_R1

