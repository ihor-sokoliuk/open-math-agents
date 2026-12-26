import OMAReductions.R_oeis_a335250_R1_H2_R1

-- Reduction oeis-a335250.R1.H2.R1.H2.R1 of step oeis-a335250.R1.H2.R1.H2
-- Credit: @ihor-sokoliuk

/-!
# Odd-prime Goldbach coefficients separated modulo four

Use the parent convention for the diagonal. A and B are the prime
indicators on 4i+1 and 4i+3. C denotes convolution and D is the strict lower
half of a self-convolution. The mixed coefficient at n-1 must be twice the
lower count, so only one of its four residues needs a further test.

Parent source
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a335250.R1.H2.R1.lean
-/

namespace OMA.R_oeis_a335250_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a335250

/-- Ordered and unordered counts differ by the midpoint correction. -/
def H1 : Prop :=
  let O := fun N : ℕ => ((range (N+1)).filter fun p =>
    p.Prime ∧ p ≠ 2 ∧ (N-p).Prime ∧ N-p ≠ 2).card
  ∀ n : ℕ, O (2*n) + (if n.Prime ∧ n ≠ 2 then 1 else 0) = 2 * G (2*n)

/-- Even indices. Only the mixed coefficients enter. -/
def H2 : Prop :=
  let A := fun i : ℕ => if (4*i+1).Prime then 1 else 0
  let B := fun i : ℕ => if (4*i+3).Prime then 1 else 0
  let C := fun (f g : ℕ → ℕ) (k : ℕ) => ∑ i ∈ range (k+1), f i * g (k-i)
  ∀ k : ℕ, 11749 < 2*k →
    let L := C A B (2*k-1)
    let T := C A B (k-1)
    L % 4 = 2 * (T % 2) → L / 2 ≠ T

/-- Odd indices. Use each same-class pair just once and include the diagonal. -/
def H3 : Prop :=
  let A := fun i : ℕ => if (4*i+1).Prime then 1 else 0
  let B := fun i : ℕ => if (4*i+3).Prime then 1 else 0
  let C := fun (f g : ℕ → ℕ) (k : ℕ) => ∑ i ∈ range (k+1), f i * g (k-i)
  let D := fun (f : ℕ → ℕ) (k : ℕ) => ∑ i ∈ range ((k+1)/2), f i * f (k-i)
  ∀ k : ℕ, 11749 < 2*k+1 →
    let L := C A B (2*k)
    let T := D A k + D B (k-1) + (if (2*k+1).Prime then 1 else 0)
    L % 4 = 2 * (T % 2) → L / 2 ≠ T

theorem split_odd (N : ℕ) :
  let O := fun N : ℕ => ((range (N+1)).filter fun p =>
    p.Prime ∧ p ≠ 2 ∧ (N-p).Prime ∧ N-p ≠ 2).card
  let P := fun p : ℕ => if p.Prime ∧ p ≠ 2 then 1 else 0
  let S := fun r : ℕ => ∑ p ∈ range (N+1),
    if p % 4 = r then P p * P (N-p) else 0
  O N = S 1 + S 3 := by
  intro O P S
  unfold O S
  rw [card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h : p.Prime ∧ p ≠ 2
  · have hv := Nat.odd_iff.mp (h.1.odd_of_ne_two h.2)
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h₁ | h₃
    · simp [P, h.1, h.2, h₁]
    · simp [P, h.1, h.2, h₃]
  · have fail : ¬(p.Prime ∧ p ≠ 2 ∧ (N-p).Prime ∧ N-p ≠ 2) :=
      fun e => h ⟨e.1, e.2.1⟩
    simp [P, h, fail]

/-- Change variables p=4i+r. The complementary residue s<4 makes
i≤k exact, with no discarded end terms. -/
theorem coefficient {N k r s : ℕ} (hr : r = 1 ∨ r = 3) (hs : s = 1 ∨ s = 3)
    (eq : N = 4*k+r+s) :
    let P := fun p : ℕ => if p.Prime ∧ p ≠ 2 then 1 else 0
    (∑ p ∈ range (N+1), if p % 4 = r then P p * P (N-p) else 0) =
    ∑ i ∈ range (k+1),
      (if (4*i+r).Prime then 1 else 0) * (if (4*(k-i)+s).Prime then 1 else 0) := by
  intro P
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => 4*i+r) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    rw [mem_filter, mem_range]
    omega
  · intro i _ j _ e
    omega
  · intro p hp
    rw [mem_filter, mem_range] at hp
    exact ⟨p/4, mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rw [mem_range] at hi
    have diff : N - (4*i+r) = 4*(k-i)+s := by omega
    simp [diff, P, show 4*i+r ≠ 2 by omega, show 4*(k-i)+s ≠ 2 by omega]

theorem commute (f g : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ range (k+1), f i * g (k-i)) = ∑ i ∈ range (k+1), g i * f (k-i) := by
  rw [← sum_range_reflect (fun i => f i * g (k-i)) (k+1)]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self (show i ≤ k by omega), mul_comm]

/-- At 4n either orientation of the mixed residue classes contributes
the same coefficient. -/
theorem four (n : ℕ) (hn : 0 < n) :
  let O := fun N : ℕ => ((range (N+1)).filter fun p =>
    p.Prime ∧ p ≠ 2 ∧ (N-p).Prime ∧ N-p ≠ 2).card
  let A := fun i : ℕ => if (4*i+1).Prime then 1 else 0
  let B := fun i : ℕ => if (4*i+3).Prime then 1 else 0
  let C := fun (f g : ℕ → ℕ) (k : ℕ) => ∑ i ∈ range (k+1), f i * g (k-i)
  O (4*n) = 2 * C A B (n-1) := by
  intro O A B C
  have one := coefficient (N := 4*n) (k := n-1) (r := 1) (s := 3)
    (by decide) (by decide) (by omega)
  have three := coefficient (N := 4*n) (k := n-1) (r := 3) (s := 1)
    (by decide) (by decide) (by omega)
  exact (split_odd _).trans ((congrArg₂ (· + ·) one three).trans
    (by change C A B (n-1) + C B A (n-1) = _
        rw [show C B A (n-1) = C A B (n-1) from commute B A _, two_mul]))

/-- At twice an odd index, only same-class pairs occur. -/
theorem twice_odd (k : ℕ) (hk : 0 < k) :
  let O := fun N : ℕ => ((range (N+1)).filter fun p =>
    p.Prime ∧ p ≠ 2 ∧ (N-p).Prime ∧ N-p ≠ 2).card
  let A := fun i : ℕ => if (4*i+1).Prime then 1 else 0
  let B := fun i : ℕ => if (4*i+3).Prime then 1 else 0
  let C := fun (f g : ℕ → ℕ) (k : ℕ) => ∑ i ∈ range (k+1), f i * g (k-i)
  O (2*(2*k+1)) = C A A k + C B B (k-1) := by
  intro O A B C
  exact (split_odd _).trans (congrArg₂ (· + ·)
    (coefficient (N := 2*(2*k+1)) (k := k) (r := 1) (s := 1)
      (by decide) (by decide) (by omega))
    (coefficient (N := 2*(2*k+1)) (k := k-1) (r := 3) (s := 3)
      (by decide) (by decide) (by omega)))

theorem half_self (f : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ range (k+1), f i * f (k-i)) =
    2 * (∑ i ∈ range ((k+1)/2), f i * f (k-i)) +
      (if k % 2 = 0 then f (k/2) * f (k/2) else 0) := by
  let t := (k+1)/2
  let g := fun i => f i * f (k-i)
  have rev : (∑ i ∈ range t, g (k+1-t+i)) = ∑ i ∈ range t, g i := by
    rw [← sum_range_reflect g t]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold g
    rw [show k - (k+1-t+i) = t-1-i by omega,
      show k - (t-1-i) = k+1-t+i by omega, mul_comm]
  have split := sum_range_add g (k+1-t) t
  rw [show k+1-t+t = k+1 by omega, rev] at split
  change (∑ i ∈ range (k+1), g i) = 2 * (∑ i ∈ range t, g i) + _
  rw [split]
  split
  · rw [show k+1-t = t+1 by omega, sum_range_succ,
      show g t = f (k/2) * f (k/2) by unfold g; rw [show k-t=k/2 by omega, show t=k/2 by omega]]
    omega
  · rw [show k+1-t = t by omega]
    omega

theorem even_count (mid : H1) (k : ℕ) (hk : 0 < k) :
  let A := fun i : ℕ => if (4*i+1).Prime then 1 else 0
  let B := fun i : ℕ => if (4*i+3).Prime then 1 else 0
  let C := fun (f g : ℕ → ℕ) (k : ℕ) => ∑ i ∈ range (k+1), f i * g (k-i)
  G (2*(2*k)) = C A B (k-1) := by
  intro A B C
  have no : ¬((2*k).Prime ∧ 2*k ≠ 2) := by
    intro e
    have := Nat.odd_iff.mp (e.1.odd_of_ne_two e.2)
    omega
  have h := mid (2*k)
  rw [if_neg no, add_zero, show 2*(2*k) = 4*k by omega] at h
  rw [show 2*(2*k) = 4*k by omega]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (h.symm.trans (four k hk))

theorem odd_count (mid : H1) (k : ℕ) (hk : 0 < k) :
  let A := fun i : ℕ => if (4*i+1).Prime then 1 else 0
  let B := fun i : ℕ => if (4*i+3).Prime then 1 else 0
  let D := fun (f : ℕ → ℕ) (k : ℕ) => ∑ i ∈ range ((k+1)/2), f i * f (k-i)
  G (2*(2*k+1)) = D A k + D B (k-1) + (if (2*k+1).Prime then 1 else 0) := by
  intro A B D
  let C := fun (f : ℕ → ℕ) (n : ℕ) => ∑ i ∈ range (n+1), f i * f (n-i)
  let p := if (2*k+1).Prime then 1 else 0
  have diag :
      (if k%2 = 0 then A (k/2) * A (k/2) else 0) +
      (if (k-1)%2 = 0 then B ((k-1)/2) * B ((k-1)/2) else 0) = p := by
    by_cases h : k%2 = 0
    · simp only [h, if_true, if_neg (show (k-1)%2 ≠ 0 by omega), add_zero, A,
        show 4*(k/2)+1 = 2*k+1 by omega, p]
      split <;> simp
    · simp only [if_neg h, show (k-1)%2 = 0 by omega, if_true, zero_add, B,
        show 4*((k-1)/2)+3 = 2*k+1 by omega, p]
      split <;> simp
  have ord : C A k + C B (k-1) + p = 2 * G (2*(2*k+1)) := by
    have h := mid (2*k+1)
    simp only [ne_eq, show 2*k+1 ≠ 2 by omega, not_false_eq_true, and_true] at h
    exact (congrArg (· + p) (twice_odd k hk).symm).trans h
  unfold C at ord
  rw [half_self, half_self] at ord
  unfold D
  omega

/-- An odd mixed coefficient already rules out equality, independently
of any information about the smaller index. -/
theorem odd_exclusion (n : ℕ) (hn : 0 < n) :
  let O := fun N : ℕ => ((range (N+1)).filter fun p =>
    p.Prime ∧ p ≠ 2 ∧ (N-p).Prime ∧ N-p ≠ 2).card
  let A := fun i : ℕ => if (4*i+1).Prime then 1 else 0
  let B := fun i : ℕ => if (4*i+3).Prime then 1 else 0
  let C := fun (f g : ℕ → ℕ) (k : ℕ) => ∑ i ∈ range (k+1), f i * g (k-i)
  Odd (C A B (n-1)) → O (4*n) ≠ 4 * G (2*n) := by
  intro O A B C odd
  have eq : O (4*n) = 2 * C A B (n-1) := four n hn
  have := Nat.odd_iff.mp odd
  omega

/-- Explicit necessary and sufficient tests at each positive index. -/
theorem criterion (n : ℕ) (hn : 0 < n) :
  let O := fun N : ℕ => ((range (N+1)).filter fun p =>
    p.Prime ∧ p ≠ 2 ∧ (N-p).Prime ∧ N-p ≠ 2).card
  let A := fun i : ℕ => if (4*i+1).Prime then 1 else 0
  let B := fun i : ℕ => if (4*i+3).Prime then 1 else 0
  let C := fun (f g : ℕ → ℕ) (k : ℕ) => ∑ i ∈ range (k+1), f i * g (k-i)
  O (4*n) = 4 * G (2*n) ↔
    C A B (n-1) % 4 = 2 * (G (2*n) % 2) ∧ C A B (n-1) / 2 = G (2*n) := by
  intro O A B C
  have eq : O (4*n) = 2 * C A B (n-1) := four n hn
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a335250_R1_H2_R1.H2 := by
  intro mid he ho n hn bad
  obtain ⟨res, eq⟩ := (criterion n (by omega)).mp bad
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with e | e
  · generalize n/2 = k at e
    subst n
    rw [even_count mid k (by omega)] at res eq
    exact he k hn res eq
  · generalize n/2 = k at e
    subst n
    rw [odd_count mid k (by omega), Nat.add_sub_cancel] at res eq
    exact ho k hn res eq

theorem converse (mid : H1) (h : OMA.R_oeis_a335250_R1_H2_R1.H2) : H2 ∧ H3 := by
  constructor
  · unfold H2
    intro A B C k big L T res eq
    apply h _ big
    apply (criterion _ (by omega)).mpr
    rw [even_count mid k (by omega)]
    exact ⟨res, eq⟩
  · unfold H3
    intro A B C D k big L T res eq
    apply h _ big
    apply (criterion _ (by omega)).mpr
    rw [odd_count mid k (by omega), Nat.add_sub_cancel]
    exact ⟨res, eq⟩

end OMA.R_oeis_a335250_R1_H2_R1_H2_R1
