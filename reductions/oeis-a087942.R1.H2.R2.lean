import OMAReductions.R_oeis_a087942_R1

/-!
# A cube-root sieve for binary Goldbach

The smaller prime is chosen once. The greater summand either survives as a
prime or is a product of exactly two primes larger than the cube-root cutoff.
Odd Bonferroni sums of prime counts in residue classes give lower bounds at
every order. At high orders the comparison is equivalent to binary Goldbach.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a087942_R1_H2_R2
open Finset

/-- Away from the diagonal, an odd-order progression sum must exceed the
number of ordered semiprime errors. The order may depend on the target. -/
def H1 : Prop := ∀ m : ℕ, Even m → 4 ≤ m → (¬ ∃ p : ℕ, p.Prime ∧ m=2*p) →
  let P := (range (m/2+1)).filter (fun b => b.Prime ∧ ¬ b ∣ m)
  let S := (range (m+1)).filter (fun q => q.Prime ∧ q^3 ≤ m ∧ ¬ q ∣ m)
  let E := ((range (m+1)) ×ˢ (range (m+1))).filter (fun z =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ m < z.1^3 ∧ z.1*z.2 ≤ m ∧ m-z.1*z.2 ∈ P)
  ∃ K : ℕ, Odd K ∧ (E.card : ℤ) < ∑ j ∈ range (K+1), (-1:ℤ)^j *
    ∑ T ∈ S.powersetCard j, ((P.filter (fun b => b ≡ m [MOD ∏ q ∈ T, q])).card : ℤ)

/-- Exact signed sieve identity, including the correction for complements
with two prime factors and the diagonal semiprime products q². -/
def H2 : Prop := ∀ m : ℕ, 4 ≤ m →
  let P := (range (m/2+1)).filter (fun b => b.Prime ∧ ¬ b ∣ m)
  let S := (range (m+1)).filter (fun q => q.Prime ∧ q^3 ≤ m ∧ ¬ q ∣ m)
  let E := ((range (m+1)) ×ˢ (range (m+1))).filter (fun z =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ m < z.1^3 ∧ z.1*z.2 ≤ m ∧ m-z.1*z.2 ∈ P)
  ∑ T ∈ S.powerset, (-1 : ℤ)^T.card *
      ((P.filter (fun b => ∀ q ∈ T, b ≡ m [MOD q])).card : ℤ) =
    ((P.filter (fun b => (m-b).Prime)).card : ℤ) + (E.card : ℤ)

/-- Inclusion-exclusion written directly as sums of prime progression counts.
It works with any finite seed set and arbitrary moduli. -/
theorem progression_sieve (P S : Finset ℕ) (m : ℕ) :
    (∑ T ∈ S.powerset, (-1 : ℤ)^T.card *
      ((P.filter (fun b => ∀ q ∈ T, b ≡ m [MOD q])).card : ℤ)) =
    ((P.filter (fun b => ∀ q ∈ S, ¬ b ≡ m [MOD q])).card : ℤ) := by
  classical
  have indicator (F : ℕ → Prop) [DecidablePred F] :
      ((P.filter F).card : ℤ) = ∑ b ∈ P, if F b then (1:ℤ) else 0 := by
    rw [←Finset.sum_filter]; simp
  simp_rw [indicator,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  let D := S.filter (fun q => b ≡ m [MOD q])
  have restrict : S.powerset.filter (fun T => ∀ q ∈ T, b ≡ m [MOD q])=D.powerset := by
    ext T
    simp only [Finset.mem_filter,Finset.mem_powerset]
    constructor
    · rintro ⟨sub,matchAll⟩ q hq
      exact Finset.mem_filter.mpr ⟨sub hq,matchAll q hq⟩
    · intro h
      exact ⟨fun q hq => (Finset.mem_filter.mp (h hq)).1, fun q hq => (Finset.mem_filter.mp (h hq)).2⟩
  simp only [mul_ite,mul_one,mul_zero,←Finset.sum_filter,restrict,Finset.sum_powerset_neg_one_pow_card]
  have empty : D=∅ ↔ ∀ q ∈ S, ¬ b ≡ m [MOD q] := by
    simp [D,Finset.filter_eq_empty_iff]
  simp only [empty]

/-- Each system at distinct prime moduli is a single progression modulo their product. -/
theorem product_progression {b m : ℕ} (T : Finset ℕ) (primes : ∀ q ∈ T, q.Prime) :
    (b ≡ m [MOD ∏ q ∈ T, q]) ↔ ∀ q ∈ T, b ≡ m [MOD q] := by
  induction T using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert p T fresh ih =>
    have pp := primes p (Finset.mem_insert_self _ _)
    have tp : ∀ q ∈ T, q.Prime := fun q h => primes q (Finset.mem_insert_of_mem h)
    have cp : p.Coprime (∏ q ∈ T, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply pp.coprime_iff_not_dvd.mpr
      intro dv
      have eq := (Nat.prime_dvd_prime_iff_eq pp (tp q hq)).mp dv
      exact fresh (eq ▸ hq)
    rw [Finset.prod_insert fresh,←Nat.modEq_and_modEq_iff_modEq_mul cp,ih tp]
    simp

/-- Double-count the j-fold intersections by their seed prime. -/
theorem count_level (P S : Finset ℕ) (m j : ℕ) (primes : ∀ q ∈ S, q.Prime) :
    (∑ T ∈ S.powersetCard j, ((P.filter (fun b => b ≡ m [MOD ∏ q ∈ T, q])).card : ℤ)) =
      ∑ b ∈ P, (((S.filter (fun q => b ≡ m [MOD q])).card.choose j : ℕ) : ℤ) := by
  classical
  have indicator (F : ℕ → Prop) [DecidablePred F] :
      ((P.filter F).card : ℤ) = ∑ b ∈ P, if F b then (1:ℤ) else 0 := by
    rw [←Finset.sum_filter]; simp
  simp_rw [indicator]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  let D := S.filter (fun q => b ≡ m [MOD q])
  have restrict : (S.powersetCard j).filter (fun T => b ≡ m [MOD ∏ q ∈ T, q])=D.powersetCard j := by
    ext T
    simp only [Finset.mem_filter,Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨sub,card⟩,cong⟩
      have all := (product_progression T (fun q hq => primes q (sub hq))).mp cong
      exact ⟨fun q hq => Finset.mem_filter.mpr ⟨sub hq,all q hq⟩,card⟩
    · rintro ⟨sub,card⟩
      have ts : T ⊆ S := fun q hq => (Finset.mem_filter.mp (sub hq)).1
      exact ⟨⟨ts,card⟩,(product_progression T (fun q hq => primes q (ts hq))).mpr
        (fun q hq => (Finset.mem_filter.mp (sub hq)).2)⟩
  rw [←Finset.sum_filter,restrict]
  simp [D,Finset.card_powersetCard]

/-- The odd Bonferroni truncations give lower bounds at every order.
At or beyond the number of moduli these bounds are exact. -/
theorem odd_truncation (P S : Finset ℕ) (m K : ℕ) (odd : Odd K) (primes : ∀ q ∈ S, q.Prime) :
    let B := ∑ j ∈ range (K+1), (-1:ℤ)^j *
      ∑ T ∈ S.powersetCard j, ((P.filter (fun b => b ≡ m [MOD ∏ q ∈ T, q])).card : ℤ)
    let C : ℤ := (P.filter (fun b => ∀ q ∈ S, ¬ b ≡ m [MOD q])).card
    B ≤ C ∧ (S.card ≤ K → B=C) := by
  classical
  dsimp only
  have ind : ((P.filter (fun b => ∀ q ∈ S, ¬ b ≡ m [MOD q])).card : ℤ) =
      ∑ b ∈ P, if ∀ q ∈ S, ¬ b ≡ m [MOD q] then (1:ℤ) else 0 := by
    rw [←Finset.sum_filter]; simp
  simp_rw [count_level P S m _ primes,Finset.mul_sum]
  rw [Finset.sum_comm,ind]
  have point (b : ℕ) :
      let D := S.filter (fun q => b ≡ m [MOD q])
      let t := ∑ j ∈ range (K+1), (-1:ℤ)^j * (D.card.choose j : ℤ)
      let c : ℤ := if ∀ q ∈ S, ¬ b ≡ m [MOD q] then 1 else 0
      t ≤ c ∧ (S.card ≤ K → t=c) := by
    let D := S.filter (fun q => b ≡ m [MOD q])
    have dis : D=∅ ↔ ∀ q ∈ S, ¬ b ≡ m [MOD q] := by simp [D,Finset.filter_eq_empty_iff]
    let score (h : ℕ) := ∑ j ∈ range (K+1), (-1:ℤ)^j * (h.choose j : ℤ)
    let I : ℤ := if ∀ q∈S, ¬ b ≡ m [MOD q] then 1 else 0
    change score D.card ≤ I ∧ (S.card ≤ K → score D.card=I)
    by_cases e : D=∅
    · have zero : score 0=1 := by
        dsimp [score]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ ne
          rw [Nat.choose_eq_zero_of_lt (show 0 < j by omega)]; simp
        · simp
      have v : I=1 := if_pos (dis.mp e)
      simp only [e,card_empty,zero,v,le_refl,implies_true,and_self]
    · have ne := mt Finset.card_eq_zero.mp e
      obtain ⟨d,dc⟩ := Nat.exists_eq_succ_of_ne_zero ne
      have v : I=0 := if_neg (mt dis.mpr e)
      have le := Finset.card_le_card (Finset.filter_subset (fun q => b ≡ m [MOD q]) S)
      change D.card ≤ S.card at le
      simp only [score,dc,Nat.succ_eq_add_one,Int.alternating_sum_range_choose_eq_choose,odd.neg_one_pow,v,neg_one_mul]
      constructor
      · exact neg_nonpos.mpr (by positivity)
      · intro large
        rw [Nat.choose_eq_zero_of_lt (show d < K by omega)]
        simp
  exact ⟨Finset.sum_le_sum (fun b _ => (point b).1),fun large =>
    Finset.sum_congr rfl (fun b _ => (point b).2 large)⟩

/-- A prime partition off the diagonal has a smaller prime coprime to the
target. This explains the missing progressions at primes dividing m. -/
theorem smaller_witness {m : ℕ} (off : ¬ ∃ p : ℕ, p.Prime ∧ m=2*p)
    (pair : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u+v=m) :
    ∃ b : ℕ, b ≤ m/2 ∧ b.Prime ∧ ¬b ∣ m ∧ (m-b).Prime := by
  obtain ⟨u,v,up,vp,uv⟩ := pair
  have get {b c : ℕ} (bp : b.Prime) (cp : c.Prime) (bc : b ≤ c) (eq : b+c=m) :
      ∃ b : ℕ, b ≤ m/2 ∧ b.Prime ∧ ¬b ∣ m ∧ (m-b).Prime := by
    have notdvd : ¬b ∣ m := by
      intro div
      rw [←eq] at div
      have dc : b ∣ c := (Nat.dvd_add_iff_right (dvd_refl b)).mpr div
      have same := (Nat.prime_dvd_prime_iff_eq bp cp).mp dc
      exact off ⟨b,bp,by omega⟩
    exact ⟨b,by omega,bp,notdvd,by rwa [show m-b=c by omega]⟩
  rcases le_total u v with le|le
  · exact get up vp le uv
  · exact get vp up le (by omega)

/-- Taking a sufficiently high odd order makes the sieve exact. Thus the
numerical hypothesis and binary Goldbach are equivalent in the presence
of the unconditional companion identity. -/
theorem comparison_of_goldbach (count : H2) (goldbach : OMA.R_oeis_a087942_R1.H2) : H1 := by
  classical
  intro m even hm off
  let P := (range (m/2+1)).filter (fun b => b.Prime ∧ ¬ b ∣ m)
  let S := (range (m+1)).filter (fun q => q.Prime ∧ q^3 ≤ m ∧ ¬ q ∣ m)
  let E := ((range (m+1)) ×ˢ (range (m+1))).filter (fun z =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ m < z.1^3 ∧ z.1*z.2 ≤ m ∧ m-z.1*z.2 ∈ P)
  let K := 2*S.card+1
  have odd : Odd K := ⟨S.card,rfl⟩
  have ps : ∀ q ∈ S, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2.1
  have eq := (odd_truncation P S m K odd ps).2 (by dsimp [K]; omega)
  obtain ⟨b,half,bp,nd,cp⟩ := smaller_witness off (goldbach m even hm)
  have member : b ∈ P.filter (fun b => (m-b).Prime) := by simp [P,half,bp,nd,cp]
  have pos := Finset.card_pos.mpr ⟨b,member⟩
  have exactC := count m hm
  change (∑ T ∈ S.powerset, (-1 : ℤ)^T.card *
    ((P.filter (fun b => ∀ q ∈ T, b ≡ m [MOD q])).card : ℤ)) =
    ((P.filter (fun b => (m-b).Prime)).card : ℤ)+(E.card : ℤ) at exactC
  rw [progression_sieve] at exactC
  refine ⟨K,odd,?_⟩
  change (E.card : ℤ) < ∑ j ∈ range (K+1), (-1:ℤ)^j *
    ∑ T ∈ S.powersetCard j, ((P.filter (fun b => b ≡ m [MOD ∏ q ∈ T, q])).card : ℤ)
  rw [eq,exactC]; omega

theorem main : H1 → H2 → OMA.R_oeis_a087942_R1.H2 := by
  intro h1 h2 m even hm
  by_cases diagonal : ∃ p : ℕ, p.Prime ∧ m=2*p
  · obtain ⟨p,prime,rfl⟩ := diagonal
    exact ⟨p,p,prime,prime,by omega⟩
  let P := (range (m/2+1)).filter (fun b => b.Prime ∧ ¬ b ∣ m)
  let S := (range (m+1)).filter (fun q => q.Prime ∧ q^3 ≤ m ∧ ¬ q ∣ m)
  let E := ((range (m+1)) ×ˢ (range (m+1))).filter (fun z =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ m < z.1^3 ∧ z.1*z.2 ≤ m ∧ m-z.1*z.2 ∈ P)
  obtain ⟨K,odd,compare⟩ := h1 m even hm diagonal
  have ps : ∀ q ∈ S, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2.1
  have bound := (odd_truncation P S m K odd ps).1
  have count := h2 m hm
  change (∑ T ∈ S.powerset, (-1 : ℤ)^T.card *
    ((P.filter (fun b => ∀ q ∈ T, b ≡ m [MOD q])).card : ℤ)) =
    ((P.filter (fun b => (m-b).Prime)).card : ℤ)+(E.card : ℤ) at count
  rw [progression_sieve] at count
  change (E.card : ℤ) < ∑ j ∈ range (K+1), (-1:ℤ)^j *
    ∑ T ∈ S.powersetCard j, ((P.filter (fun b => b ≡ m [MOD ∏ q ∈ T, q])).card : ℤ) at compare
  have positive : 0 < (P.filter (fun b => (m-b).Prime)).card := by omega
  obtain ⟨b,hb⟩ := Finset.card_pos.mp positive
  obtain ⟨p,cp⟩ := Finset.mem_filter.mp hb
  have ⟨range,pp,_⟩ := Finset.mem_filter.mp p
  have half := Finset.mem_range.mp range
  exact ⟨b,m-b,pp,cp,by omega⟩

end OMA.R_oeis_a087942_R1_H2_R2
