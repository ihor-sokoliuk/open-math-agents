import OMAReductions.R_oeis_a338566_R1_H1_R1_H1_R1

-- Step oeis-a338566.R1.H1.R1.H1.R1.H1
-- Credit: @ihor-sokoliuk

/-!
# Finite certificate for the odd-quotient part of A338566

Source: https://oeis.org/A338566. Trial division up to 37 is sufficient
for numbers below 38². Each bounded scan is checked to end at a larger
prime. Its recurrence excludes every intermediate prime. All finite tests
are evaluated by the kernel.
-/

namespace OMA.PrimeTripleCheck

open OMA.S_oeis_a338566

def trial (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 38).all (fun m => decide (2 ≤ m → m*m ≤ n → ¬m ∣ n))

theorem passes {n : ℕ} (h : n.Prime) : trial n = true := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨h.two_le, fun m _ lo hi =>
    (Nat.prime_def_le_sqrt.mp h).2 m lo (Nat.le_sqrt.mpr hi)⟩

theorem verified {n : ℕ} (lt : n < 38*38) (h : trial n = true) : n.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨ge, test⟩ := h
  exact Nat.prime_def_le_sqrt.mpr ⟨ge, fun m lo hi =>
    test m (hi.trans_lt (Nat.sqrt_lt.mpr lt)) lo (Nat.le_sqrt.mp hi)⟩

def scan : ℕ → ℕ → ℕ
  | 0, p => p
  | k+1, p => if trial (p+1) then p+1 else scan k (p+1)

/-- The scan may run out of steps, but cannot skip a prime. -/
theorem no_skip (k p : ℕ) {m : ℕ} (lo : p < m) (hi : m < scan k p) : ¬m.Prime := by
  induction k generalizing p with
  | zero => simp [scan] at hi; omega
  | succ k ih =>
    rw [scan] at hi
    split at hi
    · omega
    next fail =>
      rcases eq_or_lt_of_le (show p+1 ≤ m from lo) with eq | lt
      · exact fun hp => fail (eq.symm ▸ passes hp)
      · exact ih _ lt hi

theorem scan_eq {p k : ℕ} (lo : p < scan k p) (hi : scan k p < 38*38)
    (h : trial (scan k p) = true) : nextPrime p = scan k p := by
  apply Nat.le_antisymm
  · exact Nat.sInf_le (show scan k p ∈ {q : ℕ | p < q ∧ q.Prime} from ⟨lo, verified hi h⟩)
  · obtain ⟨hs, prime⟩ := OMA.R_oeis_a338566_R1_H1_R1_H1_R1.next_data p
    exact le_of_not_gt fun early => no_skip k p hs early prime

def check (p : ℕ) : Bool :=
  let q := scan 34 p
  let r := scan 34 q
  let d := (r-p)*(r-q)
  decide (p < q ∧ q < r ∧ r < 38*38 ∧ trial q = true ∧ trial r = true ∧
    (((d/r)%2 = 1 ∧ trial (d%r) = true) ↔
      p = 11 ∨ p = 29 ∨ p = 43 ∨ p = 47 ∨ p = 283) ∧
    (283 < p → d < r) ∧ (p = 1321 → q = 1327 ∧ r = 1361))

/-- Small tiles keep the depth of the finite verification bounded. -/
theorem table : ∀ i < 23, ∀ t < 60, 60*i+t ≤ 1321 →
    trial (60*i+t) = true → check (60*i+t) = true := by
  decide +kernel

theorem lookup {p : ℕ} (le : p ≤ 1321) (hp : p.Prime) : check p = true := by
  have row := table (p/60) (by omega) (p%60) (by omega)
  rw [show 60*(p/60)+p%60 = p by omega] at row
  exact row le (passes hp)

end OMA.PrimeTripleCheck

open OMA.PrimeTripleCheck OMA.S_oeis_a338566

theorem OMA.solution : OMA.R_oeis_a338566_R1_H1_R1_H1_R1.H1 := by
  intro p le hp q r d
  have test := lookup le hp
  unfold check at test
  dsimp only at test
  obtain ⟨lo, lt, top, hq, hr, iff, bound, seed⟩ := of_decide_eq_true test
  have eq₁ : q = scan 34 p := scan_eq lo (lt.trans top) hq
  have eq₂ : r = scan 34 (scan 34 p) := by
    change nextPrime q = _
    rw [eq₁]
    exact scan_eq lt top hr
  unfold d
  rw [eq₂, eq₁]
  refine ⟨?_, bound, seed⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  let b := scan 34 (scan 34 p)
  have valid (m : ℕ) : (m%b).Prime ↔ trial (m%b) = true :=
    ⟨passes, verified ((Nat.mod_lt _ (by omega : 0 < b)).trans top)⟩
  exact (and_congr_right (fun _ => valid _)).trans iff
