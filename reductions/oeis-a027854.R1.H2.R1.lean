import OMAReductions.R_oeis_a027854_R1

/-!
# The large composite interval via short gaps and a finite sieve

The two-thirds gap hypothesis leaves only semiprimes p v whose two
successor increments are simultaneously small. The second input tests
odd offsets at these products only against odd primes up to v.
We use Corneth.shift_prod and Corneth.successor_spec from the parent reduction.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_oeis_a027854_R1_H2_R1

open OMA.S_oeis_a027854 (shift successorPrime)

/-- A short-interval hypothesis at the two-thirds scale, in integer form. -/
def H1 : Prop := ∀ c : ℕ, 70500000000000 ^ 2 < c → ¬c.Prime →
    ∃ q : ℕ, q.Prime ∧ c < q ∧ (q - c) ^ 3 ≤ c ^ 2

/-- On the remaining pairs, the forbidden residue classes for odd primes
through v do not cover every positive offset below half the shifted width.
The diagonal p = v is included. -/
def H2 : Prop := ∀ p v : ℕ, p.Prime → v.Prime → 2 < p → p ≤ v →
    70500000000000 ^ 2 < p * v →
    let a := successorPrime p - p
    let b := successorPrime v - v
    let d := a * v + b * p + a * b
    8 * v < p ^ 2 → a ^ 3 * v < p ^ 2 → b ^ 3 * p < v ^ 2 →
    (d + 2) ^ 3 ≤ (p * v) ^ 2 →
    ∃ j : ℕ, 0 < j ∧ 2 * j < d ∧
      ∀ r : ℕ, r.Prime → 2 < r → r ≤ v → ¬ r ∣ p * v + 2 * j

/-- Least-factor decomposition and the growth of the two shifted factors. -/
def H3 : Prop := ∀ c : ℕ, 1 < c → ¬c.Prime →
    ∃ p v : ℕ, p.Prime ∧ p ≤ v ∧ c = p * v ∧
      (p + 1) * (v + 1) ≤ shift c ∧ (v.Prime ∨ p ^ 2 ≤ v)

/-- Failure to fit the candidate prime into the interval forces a gap
strictly larger than the cofactor. -/
theorem forced_gap {p v q s : ℕ} (hl : (p + 1) * (v + 1) ≤ s) (hs : s ≤ q) :
    v < q - p * v := by
  have hh := hl.trans hs
  rw [add_mul, one_mul, mul_add, mul_one] at hh
  omega

/-- Control a factor increment by the two-thirds bound, cancelling the
positive cofactor squared after cubing. -/
theorem increment_bound {p v a g : ℕ}
    (ha : a * v < g) (hg : g ^ 3 ≤ (p * v) ^ 2) : a ^ 3 * v < p ^ 2 := by
  have h : (a * v) ^ 3 < (p * v) ^ 2 :=
    (Nat.pow_lt_pow_left ha (by decide : 3 ≠ 0)).trans_le hg
  apply Nat.lt_of_mul_lt_mul_right (a := v ^ 2)
  calc
    _ = (a * v) ^ 3 := by ring
    _ < (p * v) ^ 2 := h
    _ = _ := by ring

/-- For any composite with p cubed at most the input, an interval failure
forces a gap beyond the two-thirds scale. -/
theorem large_gap {p v q s : ℕ} (hc : p ^ 2 ≤ v)
    (hl : (p + 1) * (v + 1) ≤ s) (hs : s ≤ q) :
    (p * v) ^ 2 < (q - p * v) ^ 3 := by
  by_contra! h
  have he := increment_bound (a := 1) (by rw [one_mul]; exact forced_gap hl hs) h
  simp only [one_pow, one_mul] at he
  omega

theorem shifted_pair {p v : ℕ} (hp : p.Prime) (hv : v.Prime) :
    shift (p * v) = successorPrime p * successorPrime v := by
  have hall : ∀ x ∈ [p,v], Nat.Prime x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  simpa only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil] using
    Corneth.shift_prod [p,v] hall

/-- Below the shifted semiprime the least factor of a composite never
exceeds v. Testing odd primes suffices for an odd candidate. -/
theorem sieve_prime {p v n : ℕ} (hp : p.Prime) (hv : v.Prime) (hpv : p ≤ v)
    (hn : 1 < n) (ho : Odd n) (hu : n < successorPrime p * successorPrime v)
    (hs : ∀ r : ℕ, r.Prime → 2 < r → r ≤ v → ¬ r ∣ n) : n.Prime := by
  by_contra hc
  have hr := Nat.minFac_prime hn.ne'
  have hr2 : 2 < n.minFac := by
    have hodd := Nat.odd_iff.mp (ho.coprime_two_left.coprime_dvd_right (Nat.minFac_dvd n)).odd_of_left
    have := hr.two_le
    omega
  have hmono : successorPrime p ≤ successorPrime v := by
    rcases hpv.eq_or_lt with h | h
    · exact h ▸ le_rfl
    · exact (Corneth.successor_lt hp hv h).le
  have hrle : n.minFac ≤ v := by
    by_contra! ht
    have hle := (Corneth.successor_spec hv.pos).2.2 _ hr ht
    have hh := Nat.mul_le_mul (hmono.trans hle) hle
    rw [← sq] at hh
    exact hu.not_ge (hh.trans (Nat.minFac_sq_le_self (by omega) hc))
  exact hs _ hr hr2 hrle (Nat.minFac_dvd n)

/-- The two-thirds estimate reduces a possible failure to the restricted
pairs in H2, with a two-unit margin at the composite upper endpoint. -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a027854_R1.H2 := by
  intro gap sieve split c hcut hc hcomp _
  obtain ⟨q, hq, hqc, hg⟩ := gap c hcut hcomp
  obtain ⟨p, v, hp, hpv, rfl, hl, hcase⟩ := split c hc hcomp
  by_cases hfit : q < shift (p * v)
  · exact ⟨q, hq, hqc, hfit⟩
  have hqle := le_of_not_gt hfit
  have hsmall : v < p ^ 2 := by
    by_contra! h
    exact (large_gap h hl hqle).not_ge hg
  have hv := hcase.resolve_right hsmall.not_ge
  have hp2 : 2 < p := by
    by_contra! h
    have he := hp.two_le.antisymm h
    rw [← he] at hsmall hcut
    omega
  obtain ⟨hp', hpp, _⟩ := Corneth.successor_spec hp.pos
  obtain ⟨hv', hvv, _⟩ := Corneth.successor_spec hv.pos
  rw [shifted_pair hp hv] at hqle ⊢
  have hne : successorPrime p * successorPrime v ≠ q := by
    intro he
    exact Nat.not_prime_mul hp'.ne_one hv'.ne_one (he.symm ▸ hq)
  have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hpo' := hp'.odd_of_ne_two (by omega)
  have hvo' := hv'.odd_of_ne_two (by omega)
  have hshiftodd := Nat.odd_iff.mp (hpo'.mul hvo')
  have hqodd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  let a := successorPrime p - p
  let b := successorPrime v - v
  let d := a * v + b * p + a * b
  have ha : 2 ≤ a := by
    have := Nat.odd_iff.mp hpo'
    dsimp only [a]
    omega
  have hwidth : successorPrime p * successorPrime v = p * v + d := by
    have he : successorPrime p = p + a := by dsimp only [a]; omega
    have he' : successorPrime v = v + b := by dsimp only [b]; omega
    rw [he, he']
    dsimp only [d]
    ring
  have hd : d + 2 ≤ q - p * v := by omega
  have hda : a * v < q - p * v := by dsimp only [d] at hd; omega
  have hdb : b * p < q - p * v := by dsimp only [d] at hd; omega
  have har := increment_bound hda hg
  have hbr : b ^ 3 * p < v ^ 2 := by
    apply increment_bound hdb
    rwa [mul_comm v p]
  have hbal : 8 * v < p ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right v (Nat.pow_le_pow_left ha 3)) har
  obtain ⟨j, hj, hjd, hjr⟩ := sieve p v hp hv hp2 hpv hcut hbal har hbr
    ((Nat.pow_le_pow_left hd 3).trans hg)
  change 2 * j < d at hjd
  have hub : p * v + 2 * j < successorPrime p * successorPrime v := by omega
  have hodd : Odd (p * v + 2 * j) :=
    ((hp.odd_of_ne_two (by omega)).mul (hv.odd_of_ne_two (by omega))).add_even (even_two_mul j)
  exact ⟨_, sieve_prime hp hv hpv (by omega) hodd hub hjr, by omega, hub⟩

end OMA.R_oeis_a027854_R1_H2_R1
