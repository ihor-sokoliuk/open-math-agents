import OMAReductions.R_Catalan_pillais_conjecture_R1_H2_R1
import Mathlib

/-!
# Weighted Pillai via primes of multiplicity one or two in a fixed gap

Credit: @ihor-sokoliuk

Normalize the two weighted powers by their gcd g, which divides c.
For the resulting coprime pair U,V, the cube of rad(UV) divides
rad(abc)² UV. Every prime outside the support of abc therefore occurs
in UV at least three times if at all. The open input asks for a large
prime occurring only once or twice in sufficiently large fixed-gap pairs.

The separate growth implication shows that a lower bound for the radical
at a single fixed gap at a time would suffice. No such bound is assumed
in the proof of the local multiplicity criterion.
-/

namespace OMA.R_Catalan_pillais_conjecture_R1_H2_R1_H2_R1

open UniqueFactorizationMonoid

/-- For a fixed positive gap the largest prime of multiplicity one or
two in the product of the coprime neighbors eventually exceeds any cutoff. -/
def H1 : Prop :=
  ∀ d M : ℕ, 0 < d → ∃ B : ℕ, ∀ U V : ℕ, 0 < V → U = V+d → U.Coprime V →
    B < U → ∃ q : ℕ, q.Prime ∧ M < q ∧ q ∣ U*V ∧ ¬ q^3 ∣ U*V

/-- A reusable translation between a lower bound on local multiplicities
away from the primes of S and a single divisibility involving the radical. -/
def H2 : Prop :=
  ∀ N S e : ℕ, 0 < N → 0 < S →
    ((∀ q : ℕ, q.Prime → q ∣ N → ¬ q ∣ S → q^(e+1) ∣ N) ↔
      radical N ^ (e+1) ∣ S^e * N)

lemma normalize {A B c : ℕ} (hb : 0 < B) (hc : 0 < c) (eq : A-B=c) :
    ∃ g U V d : ℕ, 0 < g ∧ 0 < V ∧ 0 < d ∧ A = g*U ∧ B = g*V ∧
      c = g*d ∧ U.Coprime V ∧ U = V+d := by
  obtain ⟨U,V,co,x,y⟩ := Nat.exists_coprime A B
  have hg := Nat.gcd_pos_of_pos_right A hb
  have div := Nat.dvd_sub (Nat.gcd_dvd_left A B) (Nat.gcd_dvd_right A B)
  rw [eq] at div
  obtain ⟨d,z⟩ := div
  rw [mul_comm U] at x
  rw [mul_comm V] at y
  have hv : 0 < V := (Nat.mul_pos_iff_of_pos_left hg).mp (y ▸ hb)
  have hd : 0 < d := (Nat.mul_pos_iff_of_pos_left hg).mp (z ▸ hc)
  refine ⟨A.gcd B,U,V,d,hg,hv,hd,x,y,z,co,Nat.mul_left_cancel hg ?_⟩
  rw [mul_add,← x,← y,← z]
  omega

lemma side_radical {a x g U n : ℕ} (ha : 0 < a) (hx : 0 < x)
    (eq : a*x^n = g*U) : radical U ∣ a*x := by
  have div : U ∣ a*x^n := by rw [eq]; exact dvd_mul_left _ _
  apply (radical_dvd_radical div (by positivity)).trans
  apply radical_mul_dvd.trans
  exact Nat.mul_dvd_mul radical_dvd_self (radical_pow_dvd.trans radical_dvd_self)

lemma product_radical {a b x y m n g U V : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (left : a*x^n = g*U) (right : b*y^m = g*V) :
    radical (U*V) ≤ a*b*x*y := by
  apply Nat.le_of_dvd (by positivity)
  rw [show a*b*x*y = (a*x)*(b*y) by ring]
  exact radical_mul_dvd.trans (Nat.mul_dvd_mul (side_radical ha hx left)
    (side_radical hb hy right))

/-- Each normalized side obeys this divisibility up to its own exponent. -/
lemma side {a x g U n e : ℕ} (ha : 0 < a) (hx : 0 < x) (en : e+1 ≤ n)
    (eq : a*x^n = g*U) : radical U ^ (e+1) ∣ a^e*(g*U) := by
  have r := side_radical ha hx eq
  apply (pow_dvd_pow_of_dvd r (e+1)).trans
  rw [← eq,mul_pow,pow_succ a,← mul_assoc]
  exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ en)

/-- Only the support of an exceptional coefficient matters. -/
lemma shrink (transfer : H2) {N S e : ℕ} (hn : 0 < N) (hs : 0 < S)
    (h : radical N ^ (e+1) ∣ S^e * N) :
    radical N ^ (e+1) ∣ radical S ^ e * N := by
  apply (transfer N _ e hn (Nat.radical_pos S)).mp
  intro q prime div outside
  apply (transfer N S e hn hs).mpr h q prime div
  intro bad
  apply outside
  rw [Nat.radical_eq_prod_primeFactors]
  exact Finset.dvd_prod_of_mem (fun p => p)
    (Nat.mem_primeFactors.mpr ⟨prime,bad,hs.ne'⟩)

/-- Cubic divisibility, with the square of the squarefree radical of abc. -/
lemma weighted (transfer : H2) {a b c x y m n g U V : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hu : 0 < U) (hv : 0 < V)
    (div : g ∣ c) (left : a*x^n = g*U) (right : b*y^m = g*V) :
    radical (U*V) ^ 3 ∣ radical (a*b*c) ^ 2 * (U*V) := by
  have ru := side (e := 2) ha hx hn left
  have rv := side (e := 2) hb hy hm right
  have collect : radical (U*V)^3 ∣ (a*b*g)^2 * (U*V) := by
    apply (pow_dvd_pow_of_dvd radical_mul_dvd 3).trans
    rw [mul_pow, show (a*b*g)^2 * (U*V) = (a^2*(g*U))*(b^2*(g*V)) by ring]
    exact Nat.mul_dvd_mul ru rv
  apply shrink transfer (e := 2) (by positivity) (by positivity)
  exact collect.trans (Nat.mul_dvd_mul_right
    (pow_dvd_pow_of_dvd (Nat.mul_dvd_mul_left (a*b) div) 2) (U*V))

lemma radical_upper {U V S : ℕ} (hu : 0 < U) (hv : 0 < V) (hs : 0 < S)
    (le : V ≤ U) (h : radical (U*V)^3 ∣ S^2 * (U*V)) :
    radical (U*V)^3 ≤ S^2 * U^2 := by
  have bd := Nat.le_of_dvd (show 0 < S^2 * (U*V) by positivity) h
  rw [pow_two U]
  exact bd.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le))

/-- A sufficient growth estimate for H1, with no uniformity across gaps.
Absorb all primes through the cutoff into one factorial. -/
lemma of_gap_growth (transfer : H2)
    (growth : ∀ d K : ℕ, 0 < d → 0 < K → ∃ B : ℕ, ∀ U V : ℕ, 0 < V →
      U = V+d → U.Coprime V → B < U → K*U^2 < radical (U*V)^3) : H1 := by
  intro d M hd
  have fac := Nat.factorial_pos M
  obtain ⟨B,grow⟩ := growth d (M.factorial^2) hd (by positivity)
  refine ⟨B,?_⟩
  intro U V hv gap cop big
  have hu : 0 < U := by omega
  by_contra none
  have dvd : radical (U*V)^3 ∣ M.factorial^2*(U*V) := by
    apply (transfer (U*V) M.factorial 2 (by positivity) fac).mp
    intro q prime div outside
    have large : M < q := lt_of_not_ge (fun h => outside (Nat.dvd_factorial prime.pos h))
    by_contra bad
    exact none ⟨q,prime,large,div,bad⟩
  exact (grow U V hv gap cop big).not_ge
    (radical_upper hu hv fac (by omega) dvd)

/-- Combine the finitely many thresholds corresponding to possible reduced gaps. -/
lemma uniform (gaps : H1) (M c : ℕ) :
    ∃ L : ℕ, ∀ d U V : ℕ, 0 < d → d ≤ c → 0 < V → U = V+d → U.Coprime V →
      L < U → ∃ q : ℕ, q.Prime ∧ M < q ∧ q ∣ U*V ∧ ¬ q^3 ∣ U*V := by
  choose B hB using fun i : ℕ => gaps (i+1) M (Nat.succ_pos i)
  refine ⟨∑ i ∈ Finset.range c, B i,?_⟩
  intro d U V hd dc hv gap cop big
  have le := Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (show d-1 < c by omega))
  exact hB (d-1) U V hv (by omega) cop (le.trans_lt big)

/-- The two hypotheses actually bound all weighted powers of exponents
at least three, without the coprimality or incomparability conditions. -/
lemma all_weighted (gaps : H1) (transfer : H2)
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ B : ℕ, ∀ x y m n : ℕ, 0 < x → 0 < y → 3 ≤ m → 3 ≤ n →
      a*x^n-b*y^m = c → x^n+y^m ≤ B := by
  obtain ⟨L,large⟩ := uniform gaps (radical (a*b*c)) c
  refine ⟨2*(c*L),?_⟩
  intro x y m n hx hy hm hn eq
  obtain ⟨g,U,V,d,hg,hv,hd,left,right,cd,cop,gap⟩ :=
    normalize (by positivity : 0 < b*y^m) hc eq
  have hu : 0 < U := by omega
  have gc : g ∣ c := ⟨d,cd⟩
  have dc : d ∣ c := ⟨g,by rw [cd,mul_comm]⟩
  have bound : U ≤ L := by
    by_contra! big
    obtain ⟨q,prime,gt,div,bad⟩ :=
      large d U V hd (Nat.le_of_dvd hc dc) hv gap cop big
    have S := Nat.radical_pos (a*b*c)
    have outside : ¬ q ∣ radical (a*b*c) := fun h => gt.not_ge (Nat.le_of_dvd S h)
    have cube := weighted transfer ha hb hc hx hy hm hn hu hv gc left right
    exact bad ((transfer (U*V) _ 2 (by positivity) S).mpr cube q prime div outside)
  have gl := Nat.mul_le_mul (Nat.le_of_dvd hc gc) bound
  have vl := Nat.mul_le_mul_left g (show V ≤ U by omega)
  have xle : x^n ≤ a*x^n := Nat.le_mul_of_pos_left _ ha
  have yle : y^m ≤ b*y^m := Nat.le_mul_of_pos_left _ hb
  omega

theorem main : H1 → H2 → OMA.R_Catalan_pillais_conjecture_R1_H2_R1.H2 := by
  intro gaps transfer a b c ha hb hc _ _
  obtain ⟨B,bound⟩ := all_weighted gaps transfer a b c ha hb hc
  exact ⟨B,fun x y m n hx hy hm hn _ _ _ _ eq =>
    bound x y m n (by omega) (by omega) hm hn eq⟩

end OMA.R_Catalan_pillais_conjecture_R1_H2_R1_H2_R1

