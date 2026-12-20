import OMAReductions.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2_H1_R1
import Mathlib

/-!
# Reconstructing the largest prime power in a three-prime hyperperfect number

Credit: @ihor-sokoliuk

Fix k and the smaller prime powers p^a and q^b. Write m = p^a q^b,
A = (k+1)m, B = k σ(m) and D = A−B. There are at most two candidate
completions, both given by explicit quotients, including the exponent
of the repeated prime. The two obstruction tests retain the Euler form
and the bounds on the smaller primes. The exponents a,b remain unbounded.

We use Lib.n_prod and Lib.master_three from the imported reduction
https://github.com/lefttosolve2/open-math-agents/blob/c47987256a912c37fc267fc1ed2a052827196655/reductions/HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.R2.lean
-/

namespace OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2_H1_R1_H2_R1

open HyperperfectNumber
open OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2.Lib

/-- The simple largest factor must be the Euler prime. Exclude primality
of the exact quotient from the two even powers. -/
def H1 : Prop :=
  ∀ k p q a b : ℕ, Odd k → 1 < k → p.Prime → q.Prime → k < p → p < q →
    p < 3*k → (p-k-1)*(q-1) < 3*k*p → 0 < a → 0 < b →
    let A := (k+1)*(p^a*q^b)
    let B := k*((∑ i ∈ Finset.range (a+1), p^i)*(∑ i ∈ Finset.range (b+1), q^i))
    let D := A-B
    let r := (B-(k-1))/D
    Even a → Even b → 0 < D → q < r → r*D + (k-1) = B → r%4 = 1 → ¬ r.Prime

/-- For a repeated largest factor the candidate prime is a floor plus one.
Exclude an exact power in the second quotient with the Euler restrictions. -/
def H2 : Prop :=
  ∀ k p q a b : ℕ, Odd k → 1 < k → p.Prime → q.Prime → k < p → p < q →
    p < 3*k → (p-k-1)*(q-1) < 3*k*p → 0 < a → 0 < b →
    let A := (k+1)*(p^a*q^b)
    let B := k*((∑ i ∈ Finset.range (a+1), p^i)*(∑ i ∈ Finset.range (b+1), q^i))
    let D := A-B
    let r := B/D + 1
    let X := (B + (k-1)*(r-1))/(A-r*D)
    let e := Nat.log r X
    0 < D → q < r → r.Prime → B < r*D → r*D < A → 2 ≤ e →
    ((p%4 = 1 ∧ a%4 = 1 ∧ Even b ∧ Even e) ∨
      (q%4 = 1 ∧ b%4 = 1 ∧ Even a ∧ Even e) ∨
      (r%4 = 1 ∧ e%4 = 1 ∧ Even a ∧ Even b)) →
    (A-r*D)*X = B + (k-1)*(r-1) → X ≠ r^e

/-- Recover a final prime power from a geometric-sum equation.
The calculation even works for composite bases above one. -/
def H3 : Prop :=
  ∀ A B c r e : ℕ, c < B → 1 < r → 0 < e →
    A * r^e + c = B * (∑ i ∈ Finset.range (e+1), r^i) →
    let D := A-B
    0 < D ∧ r*D < A ∧
    (e = 1 → r*D + c = B ∧ r = (B-c)/D) ∧
    (2 ≤ e →
      let X := (B + c*(r-1))/(A - r*D)
      B < r*D ∧ r = B/D + 1 ∧
      (A - r*D) * r^e = B + c*(r-1) ∧ X = r^e ∧ Nat.log r X = e)

/-- Keep the two specified smallest prime factors in their given order. -/
lemma last_prime {n p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (pq : p < q) (least : ∀ r ∈ n.primeFactors, r ≠ p → q ≤ r)
    (three : n.primeFactors.card = 3) :
    ∃ r, r ∈ n.primeFactors ∧ q < r ∧ n.primeFactors = {p,q,r} := by
  have two : (n.primeFactors.erase p).card = 2 := by
    rw [Finset.card_erase_of_mem hp, three]
  have hq' := Finset.mem_erase.mpr ⟨pq.ne',hq⟩
  have one : ((n.primeFactors.erase p).erase q).card = 1 := by
    rw [Finset.card_erase_of_mem hq',two]
  obtain ⟨r,only⟩ := Finset.card_eq_one.mp one
  have mem : r ∈ (n.primeFactors.erase p).erase q := by simp [only]
  obtain ⟨rq,rm⟩ := Finset.mem_erase.mp mem
  obtain ⟨rp,hr⟩ := Finset.mem_erase.mp rm
  refine ⟨r,hr,lt_of_le_of_ne (least r hr rp) rq.symm,?_⟩
  rw [← only,Finset.insert_erase hq',Finset.insert_erase hp]

lemma euler_cases {n p q r : ℕ} (pq : p < q) (qr : q < r)
    (factors : n.primeFactors = {p,q,r})
    (shape : ∃ t : ℕ, t.Prime ∧ t%4 = 1 ∧ n.factorization t%4 = 1 ∧
      ∀ u : ℕ, u ≠ t → Even (n.factorization u)) :
    (p%4 = 1 ∧ n.factorization p%4 = 1 ∧ Even (n.factorization q) ∧ Even (n.factorization r)) ∨
    (q%4 = 1 ∧ n.factorization q%4 = 1 ∧ Even (n.factorization p) ∧ Even (n.factorization r)) ∨
    (r%4 = 1 ∧ n.factorization r%4 = 1 ∧ Even (n.factorization p) ∧ Even (n.factorization q)) := by
  obtain ⟨t,_,ht,hv,even⟩ := shape
  have mem : t ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  rw [factors] at mem
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl
  · exact .inl ⟨ht,hv,even _ (by omega),even _ (by omega)⟩
  · exact .inr (.inl ⟨ht,hv,even _ (by omega),even _ (by omega)⟩)
  · exact .inr (.inr ⟨ht,hv,even _ (by omega),even _ (by omega)⟩)

lemma geometric_ge (r e : ℕ) : 1 ≤ ∑ i ∈ Finset.range (e+1), r^i := by
  rw [geom_sum_succ]
  omega

lemma apply_tests (simple : H1) (repeated : H2) (recover : H3)
    {k p q r a b e : ℕ} (odd : Odd k) (hk : 1 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (kp : k < p) (pq : p < q) (qr : q < r)
    (pbound : p < 3*k) (qbound : (p-k-1)*(q-1) < 3*k*p)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (shape : (p%4 = 1 ∧ a%4 = 1 ∧ Even b ∧ Even e) ∨
      (q%4 = 1 ∧ b%4 = 1 ∧ Even a ∧ Even e) ∨
      (r%4 = 1 ∧ e%4 = 1 ∧ Even a ∧ Even b))
    (hyp : IsHyperperfect k (p^a*q^b*r^e)) : False := by
  let A := (k+1)*(p^a*q^b)
  let B := k*((∑ i ∈ Finset.range (a+1), p^i)*(∑ i ∈ Finset.range (b+1), q^i))
  have big : k-1 < B := by
    have ge := Nat.mul_le_mul_left k (Nat.mul_le_mul (geometric_ge p a) (geometric_ge q b))
    unfold B
    omega
  have eq : A*r^e + (k-1) = B*(∑ i ∈ Finset.range (e+1), r^i) := by
    have master := master_three hp hq hr pq.ne (pq.trans qr).ne qr.ne hyp
    unfold A B
    linarith only [master,show k-1+1=k by omega]
  obtain ⟨hd,lt,first,next⟩ := recover A B (k-1) r e big hr.one_lt he eq
  by_cases one : e = 1
  · obtain ⟨linear,quot⟩ := first one
    have er : ¬ Even e := by rw [one]; decide
    rcases shape with x|x|x
    · exact er x.2.2.2
    · exact er x.2.2.2
    obtain ⟨congr,_,ea,eb⟩ := x
    have test := simple k p q a b odd hk hp hq kp pq pbound qbound ha hb
    dsimp only at test
    rw [← quot] at test
    exact test ea eb hd qr linear congr hr
  · have two : 2 ≤ e := by omega
    obtain ⟨lower,quot,power,X,log⟩ := next two
    have test := repeated k p q a b odd hk hp hq kp pq pbound qbound ha hb
    dsimp only at test
    rw [← quot,log,X] at test
    exact test hd qr hr lower lt two shape power rfl

theorem main : H1 → H2 → H3 → OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2_H1_R1.H2 := by
  intro simple repeated recover k n odd hk hyp large _ shape bounds _ three
  obtain ⟨p,q,pm,qm,pq,_,second,pbound,qbound⟩ := bounds
  obtain ⟨r,rm,qr,factors⟩ := last_prime pm qm pq second three
  have euler := euler_cases pq qr factors shape
  have hp := Nat.prime_of_mem_primeFactors pm
  have hq := Nat.prime_of_mem_primeFactors qm
  have hr := Nat.prime_of_mem_primeFactors rm
  have nn : n ≠ 0 := (Nat.mem_primeFactors.mp pm).2.2
  have hp' := Nat.dvd_of_mem_primeFactors pm
  have hq' := Nat.dvd_of_mem_primeFactors qm
  have hr' := Nat.dvd_of_mem_primeFactors rm
  have prod := n_prod nn
  rw [factors,Finset.prod_insert (by simp [pq.ne,(pq.trans qr).ne]),
    Finset.prod_pair qr.ne,← mul_assoc] at prod
  exact apply_tests simple repeated recover odd hk hp hq hr (large p hp hp') pq qr
    pbound qbound (hp.factorization_pos_of_dvd nn hp') (hq.factorization_pos_of_dvd nn hq')
    (hr.factorization_pos_of_dvd nn hr') euler (by rwa [← prod])

end OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2_H1_R1_H2_R1

