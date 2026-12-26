import OMAReductions.R_oeis_a244254_R1
import Mathlib

/-!
# Liouville correlations on dyadic windows of rough affine values

Credit: @ihor-sokoliuk

The parent supplies the spacing and admissibility hypotheses.
The new condition is a strict one-sided bound on the
nonconstant terms of the finite parity expansion. H2 is unconditional.
Parent statement by perturbedmuffin.
Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/reductions/oeis-a244254.R1.lean#L12-L16
-/

open Finset ArithmeticFunction

namespace OMA.R_oeis_a244254_R1_H1_R2

/-- On cofinally many dyadic windows, the signed sum of nontrivial
Liouville correlations on the rough set is smaller than its size. -/
def H1 : Prop :=
  ∀ m d Q r : ℕ, 0 < m → 0 < d → 0 < Q →
    d = (m + 1).factorial * (2 * (m + 1).factorial + 1) →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i ≤ m, ¬ p ∣ Q * t + r + i * d) →
    ∀ B : ℕ, ∃ k z : ℕ,
    let X := (2:ℕ)^k
    B < X ∧ 2 ≤ X ∧ z ≤ X ∧
    (z-1)^3 ≤ 2*Q*X+r+m*d ∧ 2*Q*X+r+m*d < z^3 ∧
    let I := range (m+1)
    let L := fun t i : ℕ => Q*t+r+i*d
    let R := (Ico X (2*X)).filter fun t =>
      ∀ i ∈ I, ∀ p ∈ range z, Nat.Prime p → ¬ p ∣ L t i
    (∑ S ∈ I.powerset.erase ∅, (-1:ℤ)^(S.card+1) *
      ∑ t ∈ R, liouville (∏ i ∈ S, L t i)) < (R.card:ℤ)

/-- The strict cube cutoff permits only primes and products of two primes.
The factors of a composite are ordered and may be equal. -/
def H2 : Prop :=
  ∀ n z : ℕ, 2 ≤ n → n < z^3 →
    (∀ p : ℕ, Nat.Prime p → p ∣ n → z ≤ p) →
    Nat.Prime n ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z ≤ p ∧ p ≤ q ∧ q < z^2 ∧ n = p*q

lemma prime_sign {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero,cardFactors_apply_prime hp,pow_one]

lemma rough_sign (h : H2) {n z : ℕ} (hn : 2 ≤ n) (hlt : n < z^3)
    (hr : ∀ p ∈ range z, Nat.Prime p → ¬ p ∣ n) :
    liouville n = if n.Prime then -1 else 1 := by
  by_cases hp : n.Prime
  · rw [if_pos hp,prime_sign hp]
  rw [if_neg hp]
  obtain ⟨a,b,ha,hb,_,_,_,he⟩ := (h n z hn hlt
    (fun p pr dv => le_of_not_gt fun lt => hr p (mem_range.mpr lt) pr dv)).resolve_left hp
  rw [he,liouville_apply_mul,prime_sign ha,prime_sign hb,neg_mul_neg,one_mul]

lemma product_sign (S : Finset ℕ) (f : ℕ → ℕ) :
    liouville (∏ i ∈ S, f i) = ∏ i ∈ S, liouville (f i) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty,liouville_apply_one]
  | @insert a s ha ih => rw [prod_insert ha,prod_insert ha,liouville_apply_mul,ih]

/-- A Boolean mask specifies which inputs should be primes. The remaining
inputs should be semiprimes. -/
lemma select_mask (I : Finset ℕ) (f : ℕ → ℕ) (b : ℕ → Bool)
    (h : ∀ i ∈ I, liouville (f i) = if (f i).Prime then -1 else 1) :
    (∏ i ∈ I, (1 - (if b i then (1:ℤ) else -1) * liouville (f i))) =
      if ∀ i ∈ I, ((f i).Prime ↔ b i = true) then 2^I.card else 0 := by
  split
  · rename_i ok
    rw [← prod_const]
    refine prod_congr rfl fun i hi => ?_
    simp only [h i hi,ok i hi]
    cases b i <;> norm_num
  · rename_i bad
    push Not at bad
    obtain ⟨i,hi,hne⟩ := bad
    refine prod_eq_zero hi ?_
    rw [h i hi]
    cases hb : b i <;> by_cases hp : (f i).Prime <;> simp_all

/-- Invert all subset correlations at once. The identity holds on any
finite index set and any common sample, without a distinctness assumption. -/
lemma pattern_count (I R : Finset ℕ) (L : ℕ → ℕ → ℕ) (b : ℕ → Bool)
    (h : ∀ t ∈ R, ∀ i ∈ I, liouville (L t i) = if (L t i).Prime then -1 else 1) :
    (∑ S ∈ I.powerset, (-1:ℤ)^S.card * (∏ i ∈ S, if b i then (1:ℤ) else -1) *
      ∑ t ∈ R, liouville (∏ i ∈ S, L t i)) =
    2^I.card * ((R.filter fun t => ∀ i ∈ I, ((L t i).Prime ↔ b i = true)).card:ℤ) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  have e (t : ℕ) (ht : t ∈ R) :
      (∑ S ∈ I.powerset, (-1:ℤ)^S.card * (∏ i ∈ S, if b i then (1:ℤ) else -1) *
        liouville (∏ i ∈ S, L t i)) =
      if ∀ i ∈ I, ((L t i).Prime ↔ b i = true) then (2:ℤ)^I.card else 0 := by
    rw [← select_mask I (L t) b (h t ht), Finset.prod_sub]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_const_one,mul_one,prod_mul_distrib,product_sign,mul_assoc]
  rw [sum_congr rfl e, ← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

/-- The empty subset gives the size of the sample, so the difference
in the strict test is exactly a power of two times the all-prime count. -/
lemma signed_count (I R : Finset ℕ) (L : ℕ → ℕ → ℕ)
    (h : ∀ t ∈ R, ∀ i ∈ I, liouville (L t i) = if (L t i).Prime then -1 else 1) :
    (R.card:ℤ) - (∑ S ∈ I.powerset.erase ∅, (-1:ℤ)^(S.card+1) *
      ∑ t ∈ R, liouville (∏ i ∈ S, L t i)) =
    2^I.card * ((R.filter fun t => ∀ i ∈ I, (L t i).Prime).card:ℤ) := by
  have he := pattern_count I R L (fun _ => true) h
  simp only [ite_true,prod_const_one,mul_one,iff_true] at he
  rw [← he,← add_sum_erase _ _ (empty_mem_powerset I)]
  simp only [card_empty,pow_zero,prod_empty,liouville_apply_one,sum_const,nsmul_eq_mul,
    mul_one,one_mul, pow_succ,mul_neg_one,neg_mul,sum_neg_distrib,sub_neg_eq_add]

lemma value_bounds {Q r d m X z t i : ℕ} (hQ : 0 < Q)
    (ht : t ∈ Ico X (2*X)) (hi : i ∈ range (m+1))
    (hu : 2*Q*X+r+m*d < z^3) : X ≤ Q*t+r+i*d ∧ Q*t+r+i*d < z^3 := by
  obtain ⟨hl,hh⟩ := mem_Ico.mp ht
  have hle : t ≤ Q*t := by simpa using Nat.mul_le_mul_right t hQ
  have hq : Q*t ≤ 2*Q*X := by
    rw [show 2*Q*X = Q*(2*X) by ring]
    exact Nat.mul_le_mul_left _ hh.le
  have hd := Nat.mul_le_mul_right d (Nat.le_of_lt_succ (mem_range.mp hi))
  omega

/-- On each rough point the signs classify all positions, and every
all-prime point of the original interval survived the sieve. -/
lemma window_count (h : H2) (m d Q r X z : ℕ) (hQ : 0 < Q) (hx : 2 ≤ X)
    (hz : z ≤ X) (hu : 2*Q*X+r+m*d < z^3) :
    let I := range (m+1)
    let L := fun t i : ℕ => Q*t+r+i*d
    let R := (Ico X (2*X)).filter fun t =>
      ∀ i ∈ I, ∀ p ∈ range z, Nat.Prime p → ¬ p ∣ L t i
    (R.card:ℤ) - (∑ S ∈ I.powerset.erase ∅, (-1:ℤ)^(S.card+1) *
      ∑ t ∈ R, liouville (∏ i ∈ S, L t i)) =
      2^(m+1) * (((Ico X (2*X)).filter fun t => ∀ i ∈ I, (L t i).Prime).card:ℤ) := by
  intro I L R
  have hs (t : ℕ) (ht : t ∈ R) (i : ℕ) (hi : i ∈ I) :
      liouville (L t i) = if (L t i).Prime then -1 else 1 := by
    obtain ⟨hw,hr⟩ := mem_filter.mp ht
    obtain ⟨h1,h2⟩ := value_bounds hQ hw hi hu
    exact rough_sign h (hx.trans h1) h2 (hr i hi)
  have eq : (R.filter fun t => ∀ i ∈ I, (L t i).Prime) =
      ((Ico X (2*X)).filter fun t => ∀ i ∈ I, (L t i).Prime) := by
    ext t
    constructor
    · intro ht
      obtain ⟨hr,hp⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨(mem_filter.mp hr).1,hp⟩
    · intro ht
      obtain ⟨hw,hp⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hw,?_⟩,hp⟩
      intro i hi p hpr hprime hdv
      have heq := (Nat.dvd_prime_two_le (hp i hi) hprime.two_le).mp hdv
      have hlt : p < L t i :=
        (mem_range.mp hpr).trans_le (hz.trans (value_bounds hQ hw hi hu).1)
      exact hlt.ne heq
  rw [signed_count I R L hs, eq,show I.card = m+1 from card_range _]

lemma window_iff (h : H2) (m d Q r X z : ℕ) (hQ : 0 < Q) (hx : 2 ≤ X)
    (hz : z ≤ X) (hu : 2*Q*X+r+m*d < z^3) :
    let I := range (m+1)
    let L := fun t i : ℕ => Q*t+r+i*d
    let R := (Ico X (2*X)).filter fun t =>
      ∀ i ∈ I, ∀ p ∈ range z, Nat.Prime p → ¬ p ∣ L t i
    (∑ S ∈ I.powerset.erase ∅, (-1:ℤ)^(S.card+1) *
      ∑ t ∈ R, liouville (∏ i ∈ S, L t i)) < (R.card:ℤ) ↔
    ∃ t ∈ Ico X (2*X), ∀ i ≤ m, (L t i).Prime := by
  intro I L R
  have he := window_count h m d Q r X z hQ hx hz hu
  dsimp only at he
  rw [← sub_pos,he,mul_pos_iff_of_pos_left (by positivity),Nat.cast_pos,card_pos]
  simp only [Finset.Nonempty,mem_filter,mem_range,Nat.lt_succ_iff,L]

/-- For two forms, the three nonempty subsets yield two singleton terms
and the correlation of the product. -/
lemma pair_expansion (R : Finset ℕ) (L : ℕ → ℕ → ℕ) :
    (∑ S ∈ (range 2).powerset.erase ∅, (-1:ℤ)^(S.card+1) *
      ∑ t ∈ R, liouville (∏ i ∈ S, L t i)) =
    (∑ t ∈ R, (liouville (L t 0) + liouville (L t 1))) -
      ∑ t ∈ R, liouville (L t 0 * L t 1) := by
  have he : (range 2).powerset.erase ∅ = ({{0},{1},{0,1}} : Finset (Finset ℕ)) := by decide
  rw [he,sum_insert (by decide),sum_insert (by decide),sum_singleton,sum_add_distrib]
  simp only [card_singleton,card_pair (by decide : (0:ℕ) ≠ 1),prod_singleton,
    prod_insert (by decide : (0:ℕ) ∉ ({1} : Finset ℕ))]
  ring

/-- At m=1 the prescribed spacing is 10. The criterion still includes
both singleton sums, with no assumption of individual cancellation. -/
lemma gap_ten_iff (h : H2) (Q r X z : ℕ) (hQ : 0 < Q) (hx : 2 ≤ X)
    (hz : z ≤ X) (hu : 2*Q*X+r+10 < z^3) :
    let a := fun t => Q*t+r
    let R := (Ico X (2*X)).filter fun t =>
      ∀ i ∈ range 2, ∀ p ∈ range z, Nat.Prime p → ¬ p ∣ a t + i*10
    (∑ t ∈ R, (liouville (a t) + liouville (a t + 10))) <
        (R.card:ℤ) + ∑ t ∈ R, liouville (a t * (a t + 10)) ↔
      ∃ t ∈ Ico X (2*X), (a t).Prime ∧ (a t + 10).Prime := by
  intro a R
  have he := window_iff h 1 10 Q r X z hQ hx hz (by simpa using hu)
  dsimp only at he
  rw [pair_expansion, sub_lt_iff_lt_add] at he
  simp only [zero_mul,one_mul,add_zero] at he
  rw [he]
  constructor
  · rintro ⟨t,ht,hp⟩
    exact ⟨t,ht,by simpa [a] using hp 0 (by decide),by simpa [a] using hp 1 le_rfl⟩
  · rintro ⟨t,ht,h0,h1⟩
    refine ⟨t,ht,fun i hi => ?_⟩
    interval_cases i
    · simpa [a] using h0
    · simpa [a] using h1

/-- The cutoff exists at the least integer strictly above the cube root,
even when the upper envelope itself is a perfect cube. -/
lemma cutoff {Q r d m X : ℕ} (hX : 2*Q+r+m*d < X) :
    ∃ z : ℕ, z ≤ X ∧ (z-1)^3 ≤ 2*Q*X+r+m*d ∧ 2*Q*X+r+m*d < z^3 := by
  let M := 2*Q*X+r+m*d
  have hx : 0 < X := by omega
  have he : M < X^3 := by
    have h1 : r+m*d ≤ (r+m*d)*X := by simpa using Nat.mul_le_mul_left (r+m*d) hx
    calc
      M ≤ (2*Q+r+m*d)*X := by unfold M; nlinarith
      _ < X^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hX hx
      _ ≤ X^3 := Nat.pow_le_pow_right hx (by decide)
  have hit : ∃ z : ℕ, M < z^3 := ⟨X,he⟩
  let z := Nat.find hit
  have hz : M < z^3 := Nat.find_spec hit
  have hp : 0 < z := Nat.pos_of_ne_zero fun e => by simp [e] at hz
  exact ⟨z,Nat.find_min' hit he,le_of_not_gt (Nat.find_min hit (by change z-1 < z; omega)),hz⟩

lemma dyadic {t B : ℕ} (ht : 2*B < t) :
    ∃ k : ℕ, B < 2^k ∧ t ∈ Ico (2^k) (2*2^k) := by
  let k := Nat.log 2 t
  have hu : t < 2*2^k := by
    rw [mul_comm,← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) t
  exact ⟨k,by omega,mem_Ico.mpr ⟨Nat.pow_log_le_self _ (by omega),hu⟩⟩

lemma equivalence (h : H2) : H1 ↔ OMA.R_oeis_a244254_R1.H1 := by
  constructor
  · intro he m d Q r hm hd hQ hgap hadm B
    obtain ⟨k,z,hb,hx,hz,_,hu,htest⟩ := he m d Q r hm hd hQ hgap hadm B
    obtain ⟨t,ht,hp⟩ :=
      (window_iff h m d Q r (2^k) z hQ hx hz hu).mp htest
    exact ⟨t,hb.trans_le (mem_Ico.mp ht).1,hp⟩
  · intro he m d Q r hm hd hQ hgap hadm B
    obtain ⟨t,ht,hp⟩ := he m d Q r hm hd hQ hgap hadm (2*(B+2*Q+r+m*d+1))
    obtain ⟨k,hk,ht'⟩ := dyadic ht
    have hx : 2 ≤ 2^k := by omega
    obtain ⟨z,hz,hl,hu⟩ := cutoff (Q:=Q) (r:=r) (m:=m) (d:=d) (X:=2^k) (by omega)
    exact ⟨k,z,by omega,hx,hz,hl,hu,(window_iff h m d Q r (2^k) z hQ hx hz hu).mpr
      ⟨t,ht',hp⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a244254_R1.H1 := fun he h => (equivalence h).mp he

end OMA.R_oeis_a244254_R1_H1_R2

