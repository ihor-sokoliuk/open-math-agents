import OMAReductions.R_OeisA238568_conjecture_4_R1

/-!
# Prime rank deficits in short intervals before multiples of n

Credit: @ihor-sokoliuk

Use the six positions immediately before kn, with 2 ≤ k < n. A prime
at one of these positions tests a rank deficit. If the test is positive
but the deficit at kn is not prime, a second prime must intervene.
The only possibilities are gaps two and four, and in that case the
first prime has rank π(kn−7)+1. The upper bound on these obstructions
only uses a least-prime-factor test, allowing some composite deficits.

The two estimates are sufficient conditions. Their common normalization
uses the number of windows containing at least one prime and the integer
binary logarithm of n. It does not require any estimate for how many
windows contain primes. Neither uniform estimate is proved here.
-/

open Finset
open scoped Classical

namespace OMA.R_OeisA238568_conjecture_4_R1_H2_R1

private theorem odd_not_three {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    p % 2 = 1 ∧ ¬ 3 ∣ p := by
  refine ⟨hp.eq_two_or_odd.resolve_left (by omega),fun h3 => ?_⟩
  have := hp.eq_one_or_self_of_dvd 3 h3
  omega

/-- Three distinct primes larger than three cannot fit in six positions. -/
theorem no_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : 3 < p) (hpq : p < q) (hqr : q < r) (hpr : r < p+6) : False := by
  obtain ⟨ho,hp3⟩ := odd_not_three hp h
  obtain ⟨hq',hq3⟩ := odd_not_three hq (by omega)
  obtain ⟨hr',hr3⟩ := odd_not_three hr (by omega)
  have he : q = p+2 := by omega
  have he' : r = p+4 := by omega
  have hm : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hm with hm|hm
  · exact hq3 ⟨p/3 + 1,by omega⟩
  exact hr3 ⟨p/3 + 2,by omega⟩

/-- A single prime in (a,b] adds one to the counting function. -/
private theorem single_step {a b p : ℕ} (ha : a < p) (hb : p ≤ b)
    (hp : p.Prime) (hu : ∀ q : ℕ, a < q → q ≤ b → q.Prime → q = p) :
    Nat.primeCounting b = Nat.primeCounting a + 1 := by
  have e : b.primesLE = insert p a.primesLE := by
    ext q
    simp only [Nat.mem_primesLE,mem_insert]
    constructor
    · rintro ⟨hq,hqp⟩
      rcases le_or_gt q a with hh|hh
      · exact Or.inr ⟨hh,hqp⟩
      exact Or.inl (hu q hh hq hqp)
    · rintro (rfl|⟨hq,hqp⟩)
      · exact ⟨hb,hp⟩
      exact ⟨by omega,hqp⟩
  rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting,
    e,card_insert_of_notMem (by simp [Nat.mem_primesLE,ha.not_ge])]

/-- An exact crossing test. For a prime in [m−6,m), the rank at a
composite endpoint m either stays unchanged, or increases by exactly
one. In the latter case we also know the prime's rank from the left
endpoint and the intervening prime's distance. -/
theorem crossing {p m : ℕ} (hm : 10 ≤ m) (hn : ¬ m.Prime)
    (hpm : p ∈ Ico (m-6) m) (hp : p.Prime) :
    m.primeCounting = p.primeCounting ∨
    (m.primeCounting = p.primeCounting + 1 ∧
     p.primeCounting = (m-7).primeCounting + 1 ∧
      ((p+2 < m ∧ (p+2).Prime) ∨ (p+4 < m ∧ (p+4).Prime))) := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp hpm
  by_cases h : ∃ q : ℕ, p < q ∧ q ≤ m ∧ q.Prime
  · obtain ⟨q,hpq,hqm,hq⟩ := h
    have hq' : q < m := lt_of_le_of_ne hqm (fun e => hn (e ▸ hq))
    refine Or.inr ⟨single_step hpq hqm hq ?_,single_step (by omega) le_rfl hp ?_,?_⟩
    · intro r hpr hrm hprm
      have hr' : r < m := lt_of_le_of_ne hrm (fun e => hn (e ▸ hprm))
      rcases lt_trichotomy r q with e|e|e
      · exact (no_three hp hprm hq (by omega) hpr e (by omega)).elim
      · exact e
      exact (no_three hp hq hprm (by omega) hpq e (by omega)).elim
    · intro r hr' hrp hrp'
      by_contra hne
      exact no_three hrp' hp hq (by omega) (lt_of_le_of_ne hrp hne) hpq (by omega)
    · have hpo := (odd_not_three hp (by omega)).1
      have hqo := (odd_not_three hq (by omega)).1
      have he : q = p+2 ∨ q = p+4 := by omega
      rcases he with rfl|rfl
      · exact Or.inl ⟨hq',hq⟩
      exact Or.inr ⟨hq',hq⟩
  · left
    have e : m.primesLE = p.primesLE := by
      apply Finset.Subset.antisymm _ (Nat.primesLE_mono hr.le)
      intro q hq
      obtain ⟨hqm,hqp⟩ := Nat.mem_primesLE.mp hq
      exact Nat.mem_primesLE.mpr ⟨le_of_not_gt (fun hs => h ⟨q,hs,hqm,hqp⟩),hqp⟩
    rw [← Nat.primesLE_card_eq_primeCounting,e,Nat.primesLE_card_eq_primeCounting]

/-- Lower bound for prime deficits at primes in the six-position
windows. Count windows, so a window contributes at most once. -/
def H1 : Prop :=
  ∀ n : ℕ, 5000 < n →
    let P := (Ico 2 n).filter fun k =>
      ∃ p ∈ Ico (k*n-6) (k*n), Nat.Prime p
    let C := (Ico 2 n).filter fun k =>
      ∃ p ∈ Ico (k*n-6) (k*n), Nat.Prime p ∧
        Nat.Prime (Nat.primeCounting (n^2) - Nat.primeCounting p)
    P.card < 2 * Nat.log 2 n * C.card

/-- An upper sieve bound for prime pairs near block endpoints. Use only
the count strictly before the window. No primality test of any rank
deficit is needed here. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n →
    let P := (Ico 2 n).filter fun k =>
      ∃ p ∈ Ico (k*n-6) (k*n), Nat.Prime p
    let B := (Ico 2 n).filter fun k =>
      let r := Nat.primeCounting (n^2) - (Nat.primeCounting (k*n-7) + 1)
      2 ≤ r ∧ r < r.minFac ^ 3 ∧
      ∃ p ∈ Ico (k*n-6) (k*n), Nat.Prime p ∧
        ((p+2 < k*n ∧ Nat.Prime (p+2)) ∨ (p+4 < k*n ∧ Nat.Prime (p+4)))
    2 * Nat.log 2 n * B.card ≤ P.card

/-- Every marked window contributes either a possible short-gap
obstruction or a genuine witness k. This bounds the number of distinct
witnesses below by the number of marked windows minus the obstructions. -/
theorem witness_count (n : ℕ) (hn : 5 ≤ n) :
    let C := (Ico 2 n).filter fun k =>
      ∃ p ∈ Ico (k*n-6) (k*n), Nat.Prime p ∧
        Nat.Prime (Nat.primeCounting (n^2) - Nat.primeCounting p)
    let B := (Ico 2 n).filter fun k =>
      let r := Nat.primeCounting (n^2) - (Nat.primeCounting (k*n-7) + 1)
      2 ≤ r ∧ r < r.minFac ^ 3 ∧
      ∃ p ∈ Ico (k*n-6) (k*n), Nat.Prime p ∧
        ((p+2 < k*n ∧ Nat.Prime (p+2)) ∨ (p+4 < k*n ∧ Nat.Prime (p+4)))
    let W := (Ico 2 n).filter fun k =>
      Nat.Prime (Nat.primeCounting (n^2) - Nat.primeCounting (k*n))
    C.card ≤ B.card + W.card := by
  intro C B W
  refine le_trans (card_le_card ?_) (card_union_le B W)
  intro k hk
  obtain ⟨hk',p,hp,hprime,htest⟩ := mem_filter.mp hk
  obtain ⟨hl,hr⟩ := mem_Ico.mp hk'
  have hm : 10 ≤ k*n := by nlinarith
  have hc := Nat.not_prime_mul (by omega : k ≠ 1) (by omega : n ≠ 1)
  apply mem_union.mpr
  rcases crossing hm hc hp hprime with he|⟨_,he,hgap⟩
  · right
    exact mem_filter.mpr ⟨hk',by rwa [he]⟩
  left
  rw [he] at htest
  refine mem_filter.mpr ⟨hk',htest.two_le,?_,p,hp,hprime,hgap⟩
  rw [htest.minFac_eq]
  exact lt_self_pow₀ htest.one_lt (by decide)

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_4_R1.H2 := by
  intro h1 h2 n hn
  let W := (Ico 2 n).filter fun k =>
    Nat.Prime (Nat.primeCounting (n^2) - Nat.primeCounting (k*n))
  have h := witness_count n (by omega)
  have hc := lt_of_le_of_lt (h2 n hn) (h1 n hn)
  have hw : W.Nonempty := by
    by_contra he
    have hzero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
    dsimp only [W] at hzero
    dsimp only at h
    rw [hzero,add_zero] at h
    exact hc.not_ge (Nat.mul_le_mul_left _ h)
  obtain ⟨k,hk⟩ := hw
  obtain ⟨hk',ht⟩ := mem_filter.mp hk
  obtain ⟨hl,hr⟩ := mem_Ico.mp hk'
  exact ⟨k,by omega,hr,ht⟩

end OMA.R_OeisA238568_conjecture_4_R1_H2_R1
