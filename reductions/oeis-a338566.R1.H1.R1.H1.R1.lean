import OMAReductions.R_oeis_a338566_R1_H1_R1

-- Reduction oeis-a338566.R1.H1.R1.H1.R1 of step oeis-a338566.R1.H1.R1.H1
-- Credit: @ihor-sokoliuk

/-!
# First failures of the consecutive-gap product bound

Sources: https://oeis.org/A338566 and https://lefttosolve.com/r/19501.
The gap product D=(r-p)(r-q) is compared with the third prime r.
The strict bound in the remaining tail is sufficient for the odd-quotient
classification. No implication in the reverse direction is assumed.
-/

namespace OMA.R_oeis_a338566_R1_H1_R1_H1_R1

open OMA.S_oeis_a338566

/-- A finite classification and the initial bound past the last listed
odd-quotient hit. The final triple has product 1360, just one below r. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 1321 → p.Prime →
    let q := nextPrime p
    let r := nextPrime q
    let d := (r-p)*(r-q)
    (((d/r)%2 = 1 ∧ (d%r).Prime) ↔ p ∈ ({11, 29, 43, 47, 283} : Set ℕ)) ∧
    (283 < p → d < r) ∧ (p = 1321 → q = 1327 ∧ r = 1361)

/-- Check only new records since the seed, and only when at least one
of the two gaps is large on the square-root scale. -/
def H2 : Prop :=
  let D := fun p : ℕ =>
    let q := nextPrime p
    let r := nextPrime q
    (r-p)*(r-q)
  ∀ p : ℕ, 1321 < p → p.Prime →
    let q := nextPrime p
    let r := nextPrime q
    let g := max (q-p) (r-q)
    1360 < D p → (∀ t : ℕ, 1321 ≤ t → t < p → t.Prime → D t < D p) →
    r ≤ 2*g^2 → D p < r

theorem next_data (p : ℕ) : p < nextPrime p ∧ (nextPrime p).Prime := by
  have nonempty : {q : ℕ | p < q ∧ q.Prime}.Nonempty := by
    obtain ⟨q, h, prime⟩ := Nat.exists_infinite_primes (p+1)
    exact ⟨q, h, prime⟩
  exact Nat.sInf_mem nonempty

theorem next_mono : Monotone nextPrime := by
  intro a b le
  obtain ⟨gt, prime⟩ := next_data b
  exact Nat.sInf_le (s := {q : ℕ | a < q ∧ q.Prime})
    (show nextPrime b ∈ {q : ℕ | a < q ∧ q.Prime} from ⟨le.trans_lt gt, prime⟩)

/-- The first failure against a nondecreasing threshold is necessarily
a strict record, even if only a sparse subset of indices is relevant. -/
theorem first_record (P : ℕ → Prop) (D R : ℕ → ℕ) (mono : Monotone R)
    {a : ℕ} (base : D a < R a)
    (failure : ∃ n : ℕ, a ≤ n ∧ P n ∧ R n ≤ D n) :
    ∃ n : ℕ, a < n ∧ P n ∧ R n ≤ D n ∧
      ∀ t : ℕ, a ≤ t → t < n → P t → D t < D n := by
  classical
  obtain ⟨atLeast, mem, bad⟩ := Nat.find_spec failure
  have strict : a < Nat.find failure := lt_of_le_of_ne atLeast (by
    intro eq
    rw [← eq] at bad
    exact base.not_ge bad)
  refine ⟨Nat.find failure, strict, mem, bad, ?_⟩
  intro t lo hi pt
  have ok : D t < R t :=
    lt_of_not_ge (fun ht => Nat.find_min failure hi ⟨lo, pt, ht⟩)
  exact ok.trans_le ((mono hi.le).trans bad)

theorem product_le {p q r : ℕ} (pq : p ≤ q) (qr : q ≤ r) :
    (r-p)*(r-q) ≤ 2*(max (q-p) (r-q))^2 := by
  let g := max (q-p) (r-q)
  have l : q-p ≤ g := le_max_left _ _
  have u : r-q ≤ g := le_max_right _ _
  exact (Nat.mul_le_mul (show r-p ≤ 2*g by omega) u).trans_eq (by unfold g; ring)

/-- Under the certified finite part, the record test is equivalent to the
strict product estimate on the entire tail starting just after 283. -/
theorem record_iff (cert : H1) :
  let D := fun p : ℕ =>
    let q := nextPrime p
    let r := nextPrime q
    (r-p)*(r-q)
  H2 ↔ ∀ p : ℕ, 283 < p → p.Prime → D p < nextPrime (nextPrime p) := by
  intro D
  constructor
  · intro test p big prime
    by_cases small : p ≤ 1321
    · exact (cert p small prime).2.1 big
    let R := fun t => nextPrime (nextPrime t)
    have mono : Monotone R := next_mono.comp next_mono
    have seed := (cert 1321 le_rfl (by norm_num)).2.2 rfl
    have floor : D 1321 = 1360 := by
      change (nextPrime (nextPrime 1321) - 1321) *
        (nextPrime (nextPrime 1321) - nextPrime 1321) = 1360
      rw [seed.2, seed.1]
    have base : D 1321 < R 1321 := by
      unfold R
      rw [floor, seed.2]
      decide
    by_contra! bad
    obtain ⟨n, hn, np, fail, recd⟩ := first_record Nat.Prime D R mono base
      ⟨p, by omega, prime, bad⟩
    have large : 1360 < D n := by
      rw [← floor]
      exact recd 1321 le_rfl hn (by norm_num)
    have gap := product_le (next_data n).1.le (next_data (nextPrime n)).1.le
    exact (test n hn np large recd (fail.trans gap)).not_ge fail
  · intro all p hp prime
    exact fun _ _ _ => all p (by omega) prime

/-- A bound on every single gap in the tail would suffice, but the
record test itself permits larger individual gaps. -/
theorem of_small_gaps
    (small : ∀ p : ℕ, 1321 < p → p.Prime → 2*(nextPrime p-p)^2 < nextPrime p) : H2 := by
  intro p hp prime q r g _ _ large
  have pq : p < q := (next_data p).1
  have qr : q < r := (next_data q).1
  rcases le_total (q-p) (r-q) with h | h
  · unfold g at large
    rw [max_eq_right h] at large
    exact (large.not_gt (small q (hp.trans pq) (next_data p).2)).elim
  · unfold g at large
    rw [max_eq_left h] at large
    exact (large.not_gt ((small p hp prime).trans qr)).elim

theorem main : H1 → H2 → OMA.R_oeis_a338566_R1_H1_R1.H1 := by
  intro cert test p q r d prime odd rem
  by_cases small : p ≤ 1321
  · exact (cert p small prime).1.mp ⟨odd, rem⟩
  have low : d < r := (record_iff cert).mp test p (by omega) prime
  rw [Nat.div_eq_of_lt low] at odd
  contradiction

end OMA.R_oeis_a338566_R1_H1_R1_H1_R1
