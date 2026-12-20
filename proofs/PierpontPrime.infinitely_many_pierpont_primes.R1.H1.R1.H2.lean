import OMAReductions.R_PierpontPrime_infinitely_many_pierpont_primes_R1_H1_R1

/-!
# Distinct prime divisors in the base-six generalized Fermat sequence

A positive term 6^s+1 cannot be an odd-prime-th power. If y^q=6^s+1, the
geometric factor has only the prime factor 3, and y=1 mod 3 forces q=3.
Writing y=3k+1 then supplies a nontrivial divisor coprime to 6. For the
generalized Fermat terms the remaining square case lies between squares.
Consequently a term with one distinct prime factor is prime.

Each successive 6^(2^n)−1 acquires exactly the prime support of the next
generalized Fermat term. These supports are disjoint. This proves H2, the
equivalence for a single index, and a lower bound on prime-term counts
through any finite range. The infinitude assertion H1 remains open.

Credit: @ihor-sokoliuk. The last congruence lemma specializes Mathlib's
Nat.pow_pow_add_primeFactors_one_lt. The parent problem note and Mathlib's
Nat.pow_of_pow_add_prime explain the exponent restriction.
-/
namespace OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R1_H1_R1

private theorem divisor_prime_six {p s : ℕ} (hp : p.Prime) (hd : p ∣ 6^s) :
    p=2 ∨ p=3 := by
  have h := hp.dvd_of_dvd_pow hd
  change p ∣ 2*3 at h
  rcases hp.dvd_mul.mp h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)

/-- No term with positive exponent is an odd-prime-th power. -/
theorem not_odd_power {s y q : ℕ} (hs : 0 < s) (hq : q.Prime) (hodd : Odd q) :
    y^q ≠ 6^s+1 := by
  intro heq
  have more : 0 < 6^s := by positivity
  have hy : 1 < y := by
    by_contra! small
    interval_cases y <;> simp [hq.ne_zero] at heq
  have base (d : ℕ) (hd : d ∣ 6) : (y:ZMod d)^q=1 := by
    have h := congrArg (fun z : ℕ => (z:ZMod d)) heq
    have z : (6:ZMod d)=0 := (ZMod.natCast_eq_zero_iff 6 d).mpr hd
    simpa [z,hs.ne'] using h
  have y2 : (y:ZMod 2)=1 := by
    have h := base 2 (by decide)
    rcases (show ∀ u : ZMod 2, u=0 ∨ u=1 by decide) (y:ZMod 2) with z | o
    · simp [z,hq.ne_zero] at h
    · exact o
  have y3 : (y:ZMod 3)=1 := by
    have h := base 3 (by decide)
    rcases (show ∀ u : ZMod 3, u=0 ∨ u=1 ∨ u= -1 by decide) (y:ZMod 3) with z | o | neg
    · simp [z,hq.ne_zero] at h
    · exact o
    · rw [neg,hodd.neg_one_pow] at h
      exact False.elim ((by decide : (-1:ZMod 3) ≠ 1) h)
  let G := ∑ i ∈ Finset.range q, y^i
  have geom (d : ℕ) (h : (y:ZMod d)=1) : (G:ZMod d) = (q:ZMod d) := by
    simp [G,h]
  have q2 : (q:ZMod 2)≠0 := by
    exact fun h => hodd.not_two_dvd_nat ((ZMod.natCast_eq_zero_iff q 2).mp h)
  have oddG : ¬2 ∣ G := by
    intro h
    exact q2 ((geom 2 y2).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have Gdvd : G ∣ 6^s := by
    have id := geom_sum_mul_of_one_le hy.le q
    change G*(y-1) = y^q-1 at id
    rw [heq,Nat.add_sub_cancel] at id
    exact ⟨_,id.symm⟩
  have big : 1<G := by
    have sub := Finset.sum_le_sum_of_subset_of_nonneg
      (s := Finset.range 2) (t := Finset.range q) (f := fun i => y^i)
      (Finset.range_mono hq.two_le) (fun _ _ _ => Nat.zero_le _)
    change _ ≤ G at sub
    norm_num [Finset.sum_range_succ] at sub
    omega
  have pG := Nat.minFac_prime (by omega : G ≠ 1)
  have dG := Nat.minFac_dvd G
  obtain two | three := divisor_prime_six pG (dG.trans Gdvd)
  · exact oddG (two ▸ dG)
  have d3 : 3 ∣ G := three ▸ dG
  have q3 : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp
    ((geom 3 y3).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr d3))
  have qq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp q3
  have ym : y%3=1 := by
    have h := congrArg ZMod.val y3
    rw [ZMod.val_natCast] at h
    exact h.trans (by decide)
  let k := y/3
  have yk : y=3*k+1 := by dsimp [k]; omega
  let K := 3*(k*k+k)+1
  have idG : G=3*K := by
    simp only [G,←qq,Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,zero_add,
      pow_one,yk,K]
    ring
  have small : 1<K := by
    have hk : 0 < k := by omega
    dsimp [K]; nlinarith
  have pK := Nat.minFac_prime (by omega : K≠1)
  have dK := Nat.minFac_dvd K
  have kG : K ∣ G := by rw [idG]; exact dvd_mul_left _ _
  obtain two | three := divisor_prime_six pK ((dK.trans kG).trans Gdvd)
  · exact oddG (two ▸ (dK.trans kG))
  · have h : 3 ∣ K := three ▸ dK
    dsimp [K] at h; omega

def baseTerm (n : ℕ) : ℕ := 6^(2^n)
def plusTerm (n : ℕ) : ℕ := baseTerm n+1
def lowerTerm (n : ℕ) : ℕ := baseTerm n-1

theorem base_succ (n : ℕ) : baseTerm (n+1)=(baseTerm n)^2 := by
  simp only [baseTerm,pow_succ 2 n,pow_mul]

theorem lower_succ (n : ℕ) : lowerTerm (n+1) = lowerTerm n * plusTerm n := by
  have hv : 0 < baseTerm n := by unfold baseTerm; positivity
  unfold lowerTerm plusTerm
  rw [base_succ]
  cases hx : baseTerm n with
  | zero => omega
  | succ k => simpa [pow_two,Nat.succ_eq_add_one] using
      (show (k+1)*(k+1)-1=k*(k+1+1) by
        have eq : (k+1)*(k+1)=k*(k+1+1)+1 := by ring
        omega)

theorem lower_coprime (n : ℕ) : (lowerTerm n).Coprime (plusTerm n) := by
  by_contra hc
  obtain ⟨p,pr,hl,hp⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hpow : 2 ∣ baseTerm n := (show 2 ∣ 6 by decide).trans
    (dvd_pow_self 6 (pow_ne_zero n (by decide : 2≠0)))
  have hgap : plusTerm n=lowerTerm n+2 := by
    have hv : 0<baseTerm n := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide : 6≠0))
    unfold plusTerm lowerTerm; omega
  rw [hgap] at hp
  have p2 := (Nat.dvd_add_right hl).mp hp
  have ident := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp p2
  subst p
  change 2 ∣ baseTerm n-1 at hl
  have hv : 0<baseTerm n := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide : 6≠0))
  omega

theorem earlier_factor {m n : ℕ} (hmn : m<n) : plusTerm m ∣ lowerTerm n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ n by omega)
  induction k with
  | zero => simp only [Nat.add_zero,lower_succ]; exact dvd_mul_left _ _
  | succ k ih => rw [Nat.add_succ,lower_succ]; exact dvd_mul_of_dvd_left (ih (by omega)) _

theorem pairwise_coprime {m n : ℕ} (hmn : m≠n) : (plusTerm m).Coprime (plusTerm n) := by
  rcases lt_or_gt_of_ne hmn with h | h
  · exact (lower_coprime n).coprime_dvd_left (earlier_factor h)
  · exact ((lower_coprime m).coprime_dvd_left (earlier_factor h)).symm

theorem support_increment (n : ℕ) :
    (lowerTerm (n+1)).primeFactors.card =
      (lowerTerm n).primeFactors.card + (plusTerm n).primeFactors.card := by
  rw [lower_succ,(lower_coprime n).primeFactors_mul,Finset.card_union_of_disjoint
      (lower_coprime n).disjoint_primeFactors]

theorem not_square (n y : ℕ) : y^2≠plusTerm n := by
  intro eqn
  cases n with
  | zero =>
    change y^2=7 at eqn
    by_cases h : y≤2
    · have := Nat.pow_le_pow_left h 2; omega
    · have := Nat.pow_le_pow_left (show 3≤y by omega) 2; omega
  | succ n =>
    change y^2=baseTerm (n+1)+1 at eqn
    rw [base_succ] at eqn
    have pos : 0 < baseTerm n := by unfold baseTerm; positivity
    by_cases h : y≤baseTerm n
    · have := Nat.pow_le_pow_left h 2; omega
    · have := Nat.pow_le_pow_left (show baseTerm n+1≤y by omega) 2
      nlinarith

/-- Every generalized Fermat term of base six is free of proper perfect powers. -/
theorem no_proper_power (n y k : ℕ) (hk : 1 < k) : y^k≠plusTerm n := by
  intro eqn
  let q := k.minFac
  have hp : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨c,hc⟩ := Nat.minFac_dvd k
  have h : (y^c)^q = plusTerm n := by
    rw [←pow_mul,Nat.mul_comm c q]; exact hc ▸ eqn
  rcases hp.eq_two_or_odd with two | odd
  · rw [two] at h; exact not_square n _ h
  · exact not_odd_power (pow_pos (by decide : 0 < 2) n) hp (Nat.odd_iff.mpr odd) h

theorem prime_iff_single (n : ℕ) : (plusTerm n).Prime ↔ (plusTerm n).primeFactors.card=1 := by
  rw [← isPrimePow_iff_card_primeFactors_eq_one]
  constructor
  · intro h; exact ⟨_,1,h.prime,by decide,pow_one _⟩
  · rintro ⟨p,k,hp,hk,eqn⟩
    by_cases one : k=1
    · subst k; rw [pow_one] at eqn; exact eqn ▸ (Nat.prime_iff.mpr hp)
    · exact (no_proper_power n p k (by omega) eqn).elim

theorem prime_iff_unit_increment (n : ℕ) : (plusTerm n).Prime ↔
    (lowerTerm (n+1)).primeFactors.card=(lowerTerm n).primeFactors.card+1 := by
  rw [support_increment,prime_iff_single]; omega

theorem no_shared_prime {m n p : ℕ} (ne : m≠n) (prime : p.Prime)
    (hm : p ∣ plusTerm m) : ¬p ∣ plusTerm n := by
  intro hn
  have h := (pairwise_coprime ne).gcd_eq_one
  have d := Nat.dvd_gcd hm hn
  rw [h] at d; exact prime.not_dvd_one d

/-- Count of prime terms among the first N indices is at least 2N+1−T(N). -/
theorem count_bound (N : ℕ) : 2*N+1 ≤
    ((Finset.range N).filter (fun n => (plusTerm n).Prime)).card+(lowerTerm N).primeFactors.card := by
  induction N with
  | zero => decide +kernel
  | succ n ih =>
    have ne : plusTerm n≠1 := by
      have hv : 0 < baseTerm n := by unfold baseTerm; positivity
      unfold plusTerm; omega
    have pf : 0 < (plusTerm n).primeFactors.card := Finset.card_pos.mpr
      ⟨_,Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime ne,Nat.minFac_dvd _,
        by unfold plusTerm; omega⟩⟩
    rw [support_increment,Finset.range_add_one]
    by_cases hp : (plusTerm n).Prime
    · simp only [Finset.filter_insert,if_pos hp]
      rw [Finset.card_insert_of_notMem (by simp)]
      have e := (prime_iff_single n).mp hp; omega
    · simp only [Finset.filter_insert,if_neg hp]
      have e := mt (prime_iff_single n).mpr hp; omega

/-- Specialization of Mathlib's prime-divisor congruence for generalized Fermat numbers. -/
theorem prime_divisor_form {n p : ℕ} (hp : p.Prime) (d : p ∣ plusTerm n) :
    ∃ k : ℕ, p=k*2^(n+1)+1 := by
  apply Nat.pow_pow_add_primeFactors_one_lt (a := 6) hp _ d
  intro two
  have even : 2 ∣ baseTerm n := (show 2 ∣ 6 by decide).trans
    (dvd_pow_self 6 (pow_ne_zero n (by decide : 2≠0)))
  rw [two] at d
  change 2 ∣ baseTerm n+1 at d
  omega

/-- The first three generalized Fermat terms are prime. The fourth has two explicit factors. -/
theorem initial_terms :
    (plusTerm 0).Prime ∧ (plusTerm 1).Prime ∧ (plusTerm 2).Prime ∧
      plusTerm 3=17*98801 ∧ ¬(plusTerm 3).Prime := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro h
  have d : 17 ∣ plusTerm 3 := ⟨98801,by decide +kernel⟩
  have eqn := (h.dvd_iff_eq (by decide : 17≠1)).mp d
  exact (by decide +kernel : 17≠plusTerm 3) eqn.symm

end OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R1_H1_R1

theorem OMA.solution : OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R1_H1_R1.H2 :=
  OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R1_H1_R1.prime_iff_unit_increment
