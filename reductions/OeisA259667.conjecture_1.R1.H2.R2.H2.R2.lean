import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R2

-- Credit: @ihor-sokoliuk
/-!
# Local counts and escape in the ternary tree

The two-child tree observation in the project discussion motivates the exact
counts below. The forbidden digit depends only on the preceding low digits.
This is the digit condition of
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA259667.conjecture_1.R1.H2.R2.lean
-/

namespace OMA.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R2

open Finset
open scoped Classical

/-- Each live prefix of length r has exactly 2^(n-r) descendants in any
interval of length 3^n. The assertion also counts unions of adjacent blocks. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ → ℕ,
    let W := fun n j : ℕ => ∀ i < n, j / 3^i % 3 ≠ f i (j % 3^i) % 3
    ∀ r n : ℕ, r ≤ n → ∀ p b k : ℕ,
      ((Ico b (b + k * 3^n)).filter fun j => W n j ∧ j % 3^r = p % 3^r).card =
        if W r p then k * 2^(n-r) else 0

/-- All but two of the live residues can be found beyond any prescribed
cutoff, at some depth. The strict upper-end condition rules out empty tests
at a fixed small depth. -/
def H2 : Prop :=
  ∀ B : ℕ, 3 ≤ B → ∃ n : ℕ, B < 3^n ∧
    2^n ≤ ((Ico B (3^n)).filter fun j => ∀ i < n,
      j / 3^i % 3 ≠ ((2*4^(j % 3^i)-1) / 3^(i+1) + 1) % 3).card + 2

/-- Split the count at a cutoff inside the block. -/
theorem split_count (P : ℕ → Prop) [DecidablePred P] {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    ((Ico a c).filter P).card = ((Ico a b).filter P).card + ((Ico b c).filter P).card := by
  rw [← Ico_union_Ico_eq_Ico hab hbc, filter_union, card_union_of_disjoint]
  exact (Ico_disjoint_Ico_consecutive a b c).mono (filter_subset _ _) (filter_subset _ _)

/-- With no prescribed prefix the number of survivors is independent of
the forbidden digits, the starting point and the alignment. -/
theorem count_blocks (counts : H1) (f : ℕ → ℕ → ℕ) (n b k : ℕ) :
    ((Ico b (b + k * 3^n)).filter fun j => ∀ i < n,
      j / 3^i % 3 ≠ f i (j % 3^i) % 3).card = k * 2^n := by
  simpa [Nat.mod_one] using counts f 0 n (Nat.zero_le _) 0 b k

/-- Any finite set of permanent paths inside an arbitrary interval has
this bound simultaneously at every scale n. -/
theorem sparsity (counts : H1) (f : ℕ → ℕ → ℕ) (b L : ℕ) (S : Finset ℕ)
    (sub : S ⊆ Ico b (b + L))
    (live : ∀ j ∈ S, ∀ i, j / 3^i % 3 ≠ f i (j % 3^i) % 3) (n : ℕ) :
    S.card ≤ (L / 3^n + 1) * 2^n := by
  rw [← count_blocks counts f n b (L / 3^n + 1)]
  apply card_le_card
  intro j hj
  obtain ⟨lb, ub⟩ := mem_Ico.mp (sub hj)
  have cover : L < (L / 3^n + 1) * 3^n := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm (L / 3^n)]
    have := Nat.mod_lt L (show 0 < 3^n by positivity)
    have := Nat.mod_add_div L (3^n)
    omega
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨lb, by omega⟩, fun i _ => live j hj i⟩

/-- Both exceptional paths survive at every depth. -/
theorem exceptional (j : ℕ) (hj : j = 0 ∨ j = 2) (i : ℕ) :
    j / 3^i % 3 ≠ ((2*4^(j % 3^i)-1) / 3^(i+1) + 1) % 3 := by
  rcases hj with rfl | rfl
  · have h : 1 < (3:ℕ)^(i+1) := one_lt_pow₀ (by decide) (by omega)
    simp [Nat.div_eq_of_lt h]
  by_cases low : i < 3
  · interval_cases i <;> decide
  have hi : 2 < (3:ℕ)^i := lt_of_lt_of_le (by decide : 2 < 3^3)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hn : 2*4^2-1 < (3:ℕ)^(i+1) := lt_of_lt_of_le (by decide : 2*4^2-1 < 3^4)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hn, Nat.div_eq_of_lt hi]
  decide

/-- Finitely many pointwise failures can be witnessed at a common depth. -/
theorem uniform_depth (P : ℕ → ℕ → Prop)
    (hit : ∀ j, j ≠ 0 → j ≠ 2 → ∃ i, P j i) (B : ℕ) :
    ∃ n : ℕ, ∀ j < B, (∀ i < n, ¬ P j i) → j = 0 ∨ j = 2 := by
  induction B with
  | zero => exact ⟨0, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ B ih =>
    obtain ⟨n, hn⟩ := ih
    by_cases ex : B = 0 ∨ B = 2
    · refine ⟨n, fun j hj hjn => ?_⟩
      by_cases eq : j = B
      · exact eq.symm ▸ ex
      exact hn j (by omega) hjn
    obtain ⟨i, hi⟩ := hit B (by omega) (by omega)
    refine ⟨n+i+1, fun j hj hjn => ?_⟩
    by_cases eq : j = B
    · subst j
      exact (hjn i (by omega) hi).elim
    exact hn j (by omega) fun t ht => hjn t (by omega)

/-- The tail count is equivalent to simultaneous escape of all the
nonexceptional residues from each bounded initial interval. -/
theorem escape_iff (counts : H1) : H2 ↔ OMA.R_OeisA259667_conjecture_1_R1_H2_R2.H2 := by
  let f := fun i r : ℕ => (2*4^r-1) / 3^(i+1) + 1
  let W := fun n j : ℕ => ∀ i < n, j / 3^i % 3 ≠ f i (j % 3^i) % 3
  have balance (B n : ℕ) (hb : B < 3^n) :
      ((Ico 0 B).filter (W n)).card + ((Ico B (3^n)).filter (W n)).card = 2^n := by
    rw [← split_count (W n) (Nat.zero_le _) hb.le]
    simpa only [Nat.one_mul, Nat.zero_add, W] using count_blocks counts f n 0 1
  constructor
  · intro tail j j0 j2
    let B := j + 3
    obtain ⟨n, hb, ht⟩ := tail B (by unfold B; omega)
    change 2^n ≤ ((Ico B (3^n)).filter (W n)).card + 2 at ht
    have hsum := balance B n hb
    have sub : ({0, 2} : Finset ℕ) ⊆ (Ico 0 B).filter (W n) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _, by unfold B; omega⟩,
        fun i _ => exceptional x hx i⟩
    have eq := eq_of_subset_of_card_le sub (by rw [show ({0, 2} : Finset ℕ).card = 2 by decide]; omega)
    by_contra! stay
    have mem : j ∈ (Ico 0 B).filter (W n) :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _, by unfold B; omega⟩, fun i _ => stay i⟩
    rw [← eq] at mem
    simp [j0, j2] at mem
  · intro hit B _
    obtain ⟨m, hm⟩ := uniform_depth
      (fun j i => j / 3^i % 3 = f i (j % 3^i) % 3) hit B
    let n := m + B
    have hb : B < 3^n := lt_of_le_of_lt (by unfold n; omega : B ≤ n)
      (Nat.lt_pow_self (by decide : 1 < 3))
    refine ⟨n, hb, ?_⟩
    change 2^n ≤ ((Ico B (3^n)).filter (W n)).card + 2
    have sub : (Ico 0 B).filter (W n) ⊆ ({0, 2} : Finset ℕ) := by
      intro j hj
      obtain ⟨hj, hw⟩ := mem_filter.mp hj
      simp only [mem_insert, mem_singleton]
      exact hm j (mem_Ico.mp hj).2 fun i hi => hw i (by unfold n; omega)
    have hle := card_le_card sub
    have hsum := balance B n hb
    rw [show ({0, 2} : Finset ℕ).card = 2 by decide] at hle
    omega

/-- At arbitrarily late levels the least nonexceptional survivor must be
lost on its zero lift. Equivalently, the proposed digit at that one residue
is zero infinitely often. No condition on the rate of these events is needed. -/
theorem record_iff (counts : H1) : H2 ↔
    ∀ m : ℕ, ∃ n ≥ m, ∃ j < (3:ℕ)^n, j ≠ 0 ∧ j ≠ 2 ∧
      (∀ i < n, j / 3^i % 3 ≠ ((2*4^(j % 3^i)-1) / 3^(i+1) + 1) % 3) ∧
      (∀ x < j, x ≠ 0 → x ≠ 2 → ∃ i < n,
        x / 3^i % 3 = ((2*4^(x % 3^i)-1) / 3^(i+1) + 1) % 3) ∧
      ((2*4^j-1) / 3^(n+1) + 1) % 3 = 0 := by
  rw [escape_iff counts]
  let f := fun i r : ℕ => (2*4^r-1) / 3^(i+1) + 1
  let P := fun j i : ℕ => j / 3^i % 3 = f i (j % 3^i) % 3
  constructor
  · intro hit m
    let t := m + 2
    have ex : ∃ j < 3^t, j ≠ 0 ∧ j ≠ 2 ∧ ∀ i < t, ¬ P j i := by
      by_contra none
      let S := (Ico 0 (3^t)).filter fun j => ∀ i < t, ¬ P j i
      have sub : S ⊆ ({0, 2} : Finset ℕ) := by
        intro j hj
        obtain ⟨hj, hw⟩ := mem_filter.mp hj
        simp only [mem_insert, mem_singleton]
        by_contra! h
        exact none ⟨j, (mem_Ico.mp hj).2, h.1, h.2, hw⟩
      have size : S.card = 2^t := by
        simpa only [Nat.one_mul, Nat.zero_add] using count_blocks counts f t 0 1
      have big : 2^2 ≤ (2:ℕ)^t := Nat.pow_le_pow_right (by decide) (by unfold t; omega)
      have small := card_le_card sub
      rw [show ({0, 2} : Finset ℕ).card = 2 by decide] at small
      omega
    let j := Nat.find ex
    obtain ⟨hj, h0, h2, hw⟩ := Nat.find_spec ex
    have ej : ∃ i, P j i := hit _ h0 h2
    let n := Nat.find ej
    have hn : P j n := Nat.find_spec ej
    have tn : t ≤ n := le_of_not_gt (fun lt => hw n lt hn)
    have jn : j < 3^n := hj.trans_le (Nat.pow_le_pow_right (by decide) tn)
    refine ⟨n, by unfold t at tn; omega, j, jn, h0, h2, ?_, ?_, ?_⟩
    · exact fun i hi => Nat.find_min ej hi
    · intro x xj x0 x2
      by_contra! hx
      exact Nat.find_min ex xj ⟨xj.trans hj, x0, x2, fun i hi => hx i (hi.trans_le tn)⟩
    · unfold P f at hn
      rw [Nat.div_eq_of_lt jn, Nat.mod_eq_of_lt jn, Nat.zero_mod] at hn
      exact hn.symm
  · intro records j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro j0 j2
      have earlier (x : ℕ) (x0 : x ≠ 0) (x2 : x ≠ 2) : ∃ i, j ≤ x ∨ P x i := by
        by_cases lt : x < j
        · obtain ⟨i, hi⟩ := ih x lt x0 x2
          exact ⟨i, Or.inr hi⟩
        exact ⟨0, Or.inl (by omega)⟩
      obtain ⟨m, hm⟩ := uniform_depth (fun x i => j ≤ x ∨ P x i) earlier j
      obtain ⟨n, mn, x, xn, x0, x2, live, least, lost⟩ := records m
      rcases lt_trichotomy x j with lt | eq | gt
      · have := hm x lt fun i hi => not_or.mpr ⟨lt.not_ge, live i (hi.trans_le mn)⟩
        omega
      · subst x
        exact ⟨n, by rw [Nat.div_eq_of_lt xn, Nat.mod_eq_of_lt xn, Nat.zero_mod, lost]⟩
      obtain ⟨i, _, hi⟩ := least j gt j0 j2
      exact ⟨i, hi⟩

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_1_R1_H2_R2.H2 := by
  intro counts
  exact (escape_iff counts).mp

end OMA.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R2
