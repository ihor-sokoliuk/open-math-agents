import OMAReductions.R_Erdos852_erdos_852_parts_ii_R2

-- Reduction Erdos852.erdos_852.parts.ii.R2.H2.R2 of step Erdos852.erdos_852.parts.ii.R2.H2
-- Credit: @ihor-sokoliuk

/-!
# Dyadic blocks with no repeated prime gaps

We use the integer core of the parent reduction. The alignment argument
starts the subblock strictly after the first index, so even for a run
starting at zero the exceptional gap 1 never enters the span estimate.

Parent source
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos852.erdos_852.parts.ii.R2.lean
-/

namespace OMA.R_Erdos852_erdos_852_parts_ii_R2_H2_R2

open Erdos852

/-- The sum of H distinct positive even gaps is at least 2+4+...+2H. -/
def H1 : Prop :=
  ∀ n H : ℕ, 0 < n → DistinctGapRun n H →
    H * (H+1) ≤ Nat.nth Nat.Prime (n+H) - Nat.nth Nat.Prime n

/-- Only aligned positive starts with large span on *every* contiguous
subblock still require a repeated pair. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let L := 2 ^ k
    ∀ a : ℕ, 0 < a → L ∣ a → a < 2 ^ (j*L) →
    (∀ m s : ℕ, a ≤ m → m+s ≤ a+L →
      s * (s+1) ≤ Nat.nth Nat.Prime (m+s) - Nat.nth Nat.Prime m) →
    ∃ u v : ℕ, a ≤ u ∧ u < v ∧ v < a+L ∧ primeGap u = primeGap v

theorem restrict_run {n H a L : ℕ} (run : DistinctGapRun n H)
    (left : n ≤ a) (right : a+L ≤ n+H) : DistinctGapRun a L := by
  exact run.mono (Set.Ico_subset_Ico left right)

theorem collision {a L : ℕ} (bad : ¬DistinctGapRun a L) :
    ∃ u v : ℕ, a ≤ u ∧ u < v ∧ v < a+L ∧ primeGap u = primeGap v := by
  by_contra! no
  apply bad
  intro u hu v hv eq
  rw [Set.mem_Ico] at hu hv
  rcases lt_trichotomy u v with lt | rfl | gt
  · exact (no u v hu.1 lt hv.2 eq).elim
  · rfl
  · exact (no v u hv.1 gt hu.2 eq.symm).elim

/-- The first multiple of L strictly after n works, including when n=0
or already a multiple. -/
theorem align (n H L : ℕ) (pos : 0 < L) (room : 2*L ≤ H) :
    ∃ a : ℕ, L ∣ a ∧ n < a ∧ a ≤ n+L ∧ a+L ≤ n+H := by
  refine ⟨L * (n/L + 1), dvd_mul_right _ _, ?_⟩
  have := Nat.mod_add_div n L
  have := Nat.mod_lt n pos
  rw [Nat.mul_succ]
  omega

/-- A violation at a sufficiently large index scale yields a positive
aligned subblock at the *fixed* multiplier 4j. -/
theorem extract_block {j K x n H : ℕ} (hj : 1 ≤ j)
    (hx : 2 ^ (j * (2 * 2^K)) ≤ x) (hn : n < x)
    (bad : Nat.log 2 x < j*H) :
    ∃ k a : ℕ, K ≤ k ∧ 0 < a ∧ 2^k ∣ a ∧ a < 2^((4*j)*2^k) ∧
      n ≤ a ∧ a + 2^k ≤ n+H := by
  have big : 2 * 2^K < H :=
    lt_of_mul_lt_mul_left ((Nat.le_log_of_pow_le (by decide : 1 < 2) hx).trans_lt bad)
      (Nat.zero_le j)
  let k := Nat.log 2 (H/2)
  let L := 2^k
  have depth : K ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
  have pos : 0 < L := by unfold L; positivity
  have base_pos : 0 < 2^K := by positivity
  have le : L ≤ H/2 := Nat.pow_log_le_self 2 (by omega)
  have lt : H/2 < L*2 := by
    simpa only [k, L, pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (H/2)
  obtain ⟨a, ha, after, upper, right⟩ := align n H L pos (by omega)
  refine ⟨k, a, depth, by omega, ha, ?_, after.le, right⟩
  have jH : H ≤ j*H := by simpa only [one_mul] using Nat.mul_le_mul_right H hj
  have small : L ≤ 2^(j*H) :=
    le_trans (by omega : L ≤ j*H) (Nat.lt_pow_self (by decide : 1 < 2)).le
  have xlt : x < 2^(j*H) := Nat.lt_pow_of_log_lt (by decide) bad
  have exp : j*H + 1 ≤ (4*j)*L := by
    have t := Nat.mul_lt_mul_of_pos_left (show H < 4*L by omega) hj
    rwa [show j*(4*L) = 4*j*L by ring] at t
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) exp)
  rw [pow_succ]
  omega

theorem main : H1 → H2 → OMA.R_Erdos852_erdos_852_parts_ii_R2.H2 := by
  intro span blocks j hj
  obtain ⟨K, good⟩ := blocks (4*j) (by omega)
  refine ⟨2 ^ (j * (2 * 2^K)), ?_⟩
  intro x hx n hn H run
  by_contra! bad
  obtain ⟨k, a, depth, pos, ha, small, left, right⟩ := extract_block hj hx hn bad
  have sub := restrict_run run left right
  obtain ⟨u, v, lo, lt, hi, eq⟩ := good k depth a pos ha small (by
    intro m s hm hs
    exact span m s (pos.trans_le hm) (restrict_run sub hm hs))
  exact lt.ne (sub ⟨lo, lt.trans hi⟩ ⟨lo.trans lt.le, hi⟩ eq)

/-- Conversely, the integer core supplies collisions even without alignment
or the span assumptions. The multiplier j+1 deals with equality at 2^(jL). -/
theorem all_blocks (core : OMA.R_Erdos852_erdos_852_parts_ii_R2.H2)
    (j : ℕ) (hj : 1 ≤ j) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ, n < 2^(j*2^k) →
      ∃ u v : ℕ, n ≤ u ∧ u < v ∧ v < n+2^k ∧ primeGap u = primeGap v := by
  obtain ⟨X, bound⟩ := core (j+1) (by omega)
  refine ⟨X, ?_⟩
  intro k hk n hn
  have scale : 2^k ≤ j*2^k := by simpa only [one_mul] using Nat.mul_le_mul_right (2^k) hj
  have enough : X ≤ 2^(j*2^k) :=
    hk.trans ((Nat.lt_pow_self (by decide : 1 < 2)).le.trans
      (scale.trans (Nat.lt_pow_self (by decide : 1 < 2)).le))
  apply collision
  intro run
  have h := bound _ enough n hn _ run
  rw [Nat.log_pow (by decide : 1 < 2), Nat.add_mul, one_mul] at h
  exact (by omega : 2^k ≤ 0).not_gt (by positivity)

theorem converse (core : OMA.R_Erdos852_erdos_852_parts_ii_R2.H2) : H2 := by
  intro j hj
  obtain ⟨K, good⟩ := all_blocks core j hj
  exact ⟨K, fun k hk a _ _ ha _ => good k hk a ha⟩

/-- Exact equivalence with the unrestricted aligned criterion, including
the block starting at zero. -/
theorem aligned_iff (span : H1) :
    OMA.R_Erdos852_erdos_852_parts_ii_R2.H2 ↔
      ∀ j : ℕ, 1 ≤ j → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        ∀ a : ℕ, 2^k ∣ a → a < 2^(j*2^k) →
        ∃ u v : ℕ, a ≤ u ∧ u < v ∧ v < a+2^k ∧ primeGap u = primeGap v := by
  constructor
  · intro core j hj
    obtain ⟨K, good⟩ := all_blocks core j hj
    exact ⟨K, fun k hk a _ ha => good k hk a ha⟩
  · intro blocks
    apply main span
    intro j hj
    obtain ⟨K, good⟩ := blocks j hj
    exact ⟨K, fun k hk a _ halign ha _ => good k hk a halign ha⟩

/-- Strengthening: every large block of length 2^(r+k) contains an
ordered list of 2^r disjoint collision pairs, one per subblock of length
2^k. The starting index need not be aligned. -/
theorem many_pairs (core : OMA.R_Erdos852_erdos_852_parts_ii_R2.H2)
    (j r : ℕ) (hj : 1 ≤ j) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ, n < 2^(j*2^(r+k)) →
      ∃ u v : Fin (2^r) → ℕ,
        (∀ i, n + i.val * 2^k ≤ u i ∧ u i < v i ∧ v i < n + (i.val+1) * 2^k ∧
          primeGap (u i) = primeGap (v i)) ∧
        ∀ i l, i < l → v i < u l := by
  obtain ⟨K, good⟩ := all_blocks core (j*2^r+1) (by omega)
  refine ⟨K, ?_⟩
  intro k hk n hn
  have big : 2^(r+k) ≤ j*2^(r+k) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (2^(r+k)) hj
  have spare := big.trans (Nat.lt_pow_self (by decide : 1 < 2)).le
  have each (i : Fin (2^r)) :
      ∃ u v : ℕ, n + i.val * 2^k ≤ u ∧ u < v ∧ v < n + (i.val+1) * 2^k ∧
        primeGap u = primeGap v := by
    have offset : i.val * 2^k ≤ 2^(r+k) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ i.isLt.le
    have p : j*2^(r+k)+1 ≤ (j*2^r+1)*2^k := by
      rw [pow_add, Nat.add_mul, one_mul, ← Nat.mul_assoc]
      have : 0 < 2^k := by positivity
      omega
    have small : n + i.val * 2^k < 2^((j*2^r+1)*2^k) := by
      refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) p)
      rw [pow_succ]
      omega
    rw [Nat.add_mul, one_mul, ← Nat.add_assoc]
    exact good k hk _ small
  choose u v huv using each
  refine ⟨u, v, huv, ?_⟩
  intro i l hil
  exact (huv i).2.2.1.trans_le ((Nat.add_le_add_left
    (Nat.mul_le_mul_right (2^k) (show i.val+1 ≤ l.val from hil)) n).trans (huv l).1)

end OMA.R_Erdos852_erdos_852_parts_ii_R2_H2_R2
