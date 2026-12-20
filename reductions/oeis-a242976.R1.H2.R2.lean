import OMAReductions.R_oeis_a242976_R1

namespace OMA.R_oeis_a242976_R1_H2_R2

open OMA.S_oeis_a242976 Finset
open scoped Classical

/-- Binary prefix discrepancy. The sum is over ordered pairs with room
for a positive third index, and only the second factor is centered. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n →
    let w : ℕ → ℤ := fun i => if T i then 1 else 0
    let K := ∑ i ∈ Icc 1 n, w i
    let D := (Ico 1 n ×ˢ Ico 1 n).filter fun p => p.1 + p.2 < n
    (n : ℤ) * K^2 ≤ 30 * ∑ p ∈ D, w p.1 * ((n : ℤ) * w p.2 - K)

/-- One-sided cancellation for the ternary correlation of the exactly
centered indicator. The factors have mean zero on [1,n]. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    let w : ℕ → ℤ := fun i => if T i then 1 else 0
    let K := ∑ i ∈ Icc 1 n, w i
    let d : ℕ → ℤ := fun i => (n : ℤ) * w i - K
    let D := (Ico 1 n ×ˢ Ico 1 n).filter fun p => p.1 + p.2 < n
    (-7 : ℤ) * (n : ℤ)^2 * K^3 ≤ 12 * ∑ p ∈ D, d p.1 * d p.2 * d (n - (p.1 + p.2))

/-- Orbit-size bound from ordered pairs to the actual nondecreasing triple
count. Repetitions can reduce, but never enlarge, an orbit. -/
def H3 : Prop :=
  ∀ n : ℕ,
    let w : ℕ → ℤ := fun i => if T i then 1 else 0
    let D := (Ico 1 n ×ˢ Ico 1 n).filter fun p => p.1 + p.2 < n
    (∑ p ∈ D, w p.1 * w p.2 * w (n - (p.1 + p.2))) ≤ 6 * (a n : ℤ)

theorem triangle_card (n : ℕ) :
    2 * ((Ico 1 n ×ˢ Ico 1 n).filter fun p => p.1 + p.2 < n).card =
      (n-1)*(n-1-1) := by
  let D := (Ico 1 n ×ˢ Ico 1 n).filter fun p => p.1 + p.2 < n
  have hd : D.card = ∑ i ∈ Ico 1 n, (n-1-i) := by
    calc
      _ = ∑ _p ∈ D, 1 := by simp
      _ = ∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 n, if i+j < n then 1 else 0 := by
        dsimp [D]
        rw [sum_filter, sum_product]
      _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        have he : (Ico 1 n).filter (fun j => i+j < n) = Ico 1 (n-i) := by
          ext j
          simp only [mem_filter, mem_Ico]
          omega
        rw [← sum_filter, he, sum_const, smul_eq_mul, mul_one, Nat.card_Ico]
        omega
  have hr : (∑ i ∈ Ico 1 n, (n-1-i)) = ∑ i ∈ range (n-1), i := by
    refine sum_bij' (fun i _ => n-1-i) (fun i _ => n-1-i) ?_ ?_ ?_ ?_ ?_
    all_goals intro i hi; simp only [mem_range, mem_Ico] at * <;> omega
  rw [show ((Ico 1 n ×ˢ Ico 1 n).filter fun p => p.1 + p.2 < n).card = _ from hd, hr,
    mul_comm, sum_range_id_mul_two]

theorem cycle (n : ℕ) (f : ℕ → ℕ → ℕ → ℤ) :
    let D := (Ico 1 n ×ˢ Ico 1 n).filter fun p => p.1 + p.2 < n
    (∑ p ∈ D, f p.1 p.2 (n - (p.1+p.2))) =
      ∑ p ∈ D, f p.2 (n - (p.1+p.2)) p.1 := by
  dsimp only
  symm
  refine sum_bij' (fun p _ => (p.2, n-(p.1+p.2))) (fun p _ => (n-(p.1+p.2), p.1))
    ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨i,j⟩ hp
    simp only [mem_filter, mem_product, mem_Ico, Prod.mk.injEq, and_true, true_and] at *
  all_goals first | omega | (congr 1; omega)

/-- A purely algebraic identity with arbitrary integer weights and center.
Cycling the three indices replaces all three pair terms by the same sum. -/
theorem centered_identity (n : ℕ) (w : ℕ → ℤ) (K : ℤ) :
    let D := (Ico 1 n ×ˢ Ico 1 n).filter fun p => p.1 + p.2 < n
    let d : ℕ → ℤ := fun i => (n : ℤ) * w i - K
    (n : ℤ)^3 * (∑ p ∈ D, w p.1 * w p.2 * w (n-(p.1+p.2))) =
      (∑ p ∈ D, d p.1 * d p.2 * d (n-(p.1+p.2))) +
      3 * n * K * (∑ p ∈ D, w p.1 * d p.2) + D.card * K^3 := by
  intro D d
  have h₁ : (∑ p ∈ D, w p.1 * d p.2) =
      ∑ p ∈ D, w p.2 * d (n-(p.1+p.2)) := cycle n (fun i j _ => w i * d j)
  have h₂ : (∑ p ∈ D, w p.2 * d (n-(p.1+p.2))) =
      ∑ p ∈ D, w (n-(p.1+p.2)) * d p.1 := cycle n (fun _ j k => w j * d k)
  have hp : (n : ℤ)^3 * (∑ p ∈ D, w p.1 * w p.2 * w (n-(p.1+p.2))) =
      (∑ p ∈ D, d p.1 * d p.2 * d (n-(p.1+p.2))) +
      n * K * ((∑ p ∈ D, w p.1 * d p.2) +
        (∑ p ∈ D, w p.2 * d (n-(p.1+p.2))) + (∑ p ∈ D, w (n-(p.1+p.2)) * d p.1)) +
      ∑ _p ∈ D, K^3 := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    dsimp [d]
    ring
  rw [← h₂, ← h₁, sum_const, nsmul_eq_mul] at hp
  rw [hp]
  ring

theorem quantitative (h₁ : H1) (h₂ : H2) (h₃ : H3) (n : ℕ) (hn : 1000 < n) :
    let w : ℕ → ℤ := fun i => if T i then 1 else 0
    let K := ∑ i ∈ Icc 1 n, w i
    K^3 ≤ 600 * n * (a n : ℤ) := by
  intro w K
  let D := (Ico 1 n ×ˢ Ico 1 n).filter fun p => p.1 + p.2 < n
  let d : ℕ → ℤ := fun i => (n : ℤ) * w i - K
  let O := ∑ p ∈ D, w p.1 * w p.2 * w (n-(p.1+p.2))
  let B := ∑ p ∈ D, w p.1 * d p.2
  let E := ∑ p ∈ D, d p.1 * d p.2 * d (n-(p.1+p.2))
  have hB : (n : ℤ) * K^2 ≤ 30 * B := h₁ n hn
  have hE : (-7 : ℤ) * (n : ℤ)^2 * K^3 ≤ 12 * E := h₂ n hn
  have hO : O ≤ 6 * (a n : ℤ) := h₃ n
  have he : (n : ℤ)^3 * O = E + 3 * n * K * B + D.card * K^3 :=
    centered_identity n w K
  have hK : 0 ≤ K := sum_nonneg fun i _ => by dsimp [w]; split <;> norm_num
  have hn' : (1000 : ℤ) < n := by exact_mod_cast hn
  have hd : 2 * (D.card : ℤ) = ((n : ℤ)-1) * (n-1-1 : ℤ) := by
    have hh : 2 * D.card = (n-1)*(n-1-1) := triangle_card n
    have hc := congrArg (fun x : ℕ => (x : ℤ)) hh
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n-1),
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] using hc
  have hd' : 99 * (n : ℤ)^2 ≤ 200 * D.card := by nlinarith
  have hB' := mul_le_mul_of_nonneg_left hB (show 0 ≤ (n : ℤ) * K by positivity)
  have hd'' := mul_le_mul_of_nonneg_right hd' (show 0 ≤ K^3 by positivity)
  have hO' := mul_le_mul_of_nonneg_left hO (show 0 ≤ (n : ℤ)^3 by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℤ)^2 by positivity)
  linarith only [hE, hB', hd'', hO', he, show 0 ≤ (n : ℤ)^2 * K^3 by positivity]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a242976_R1.H2 := by
  intro h₁ h₂ h₃ n hn
  have ht : T 1 := ⟨0, by simp⟩
  have hK : (0 : ℤ) < ∑ i ∈ Icc 1 n, if T i then 1 else 0 := by
    apply sum_pos' (fun i _ => by split <;> norm_num)
    exact ⟨1, mem_Icc.mpr (by omega), by simp [ht]⟩
  have hp := lt_of_lt_of_le (pow_pos hK 3) (quantitative h₁ h₂ h₃ n hn)
  by_contra! h
  rw [show a n = 0 by omega] at hp
  simp at hp

end OMA.R_oeis_a242976_R1_H2_R2
