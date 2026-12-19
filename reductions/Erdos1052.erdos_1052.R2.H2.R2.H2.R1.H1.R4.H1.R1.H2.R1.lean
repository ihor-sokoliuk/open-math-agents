import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R4_H1_R1

/-!
# A third large prime forced by branching in the binary seed

Credit: @ihor-sokoliuk

The two-adic argument bounds the smaller of p and r unless the odd
cofactors in the seed and the three shifts have large product. Cancelling
q, p and r from the support budget then produces a distinct large prime
in one of three positions. The remaining hypotheses bound the least of
three primes in each position. They remain open.

The support budget uses the ancestor theorem seed_divisibility from
https://github.com/lefttosolve2/open-math-agents/blob/c1cc1fa63d25a0249b1bb3bf31f5c744aced6c5d/reductions/Erdos1052.erdos_1052.R2.H2.R2.lean
-/

open Finset
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R4_H1_R1_H2_R1

/-- If the entire seed is a prime and its shift is twice a pair,
one of the pair is three. -/
theorem seed_exception {a p q r : ℕ} (hq : q.Prime) (hql : 3 < q)
    (hu : 2^a+1 = q) (hw : p*r*2 = 2^a+2) : 3 ∣ p ∨ 3 ∣ r := by
  have h3 : Nat.Prime 3 := by decide
  have hn : ¬ 3 ∣ (2:ℕ)^a := fun h => (by decide : ¬ 3 ∣ (2:ℕ)) (h3.dvd_of_dvd_pow h)
  have hq3 : ¬ 3 ∣ 2^a+1 := by
    rw [hu]
    exact fun h => hql.ne ((Nat.prime_dvd_prime_iff_eq h3 hq).mp h)
  have ht : 3 ∣ p*r*2 := by
    rw [hw]
    have hm : 2^a % 3 = 1 ∨ 2^a % 3 = 2 := by omega
    rcases hm with hm|hm
    · exact ⟨2^a/3 + 1,by omega⟩
    exact False.elim (hq3 ⟨2^a/3 + 1,by omega⟩)
  exact h3.dvd_mul.mp ((h3.dvd_mul.mp ht).resolve_right (by decide))

private theorem binary_dvd {i a : ℕ} (h : 2^i ≤ (2:ℕ)^a) : (2:ℕ)^i ∣ 2^a :=
  Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h)

set_option maxHeartbeats 700000 in
/-- Bounding the product of the four odd cofactors bounds the smaller
child. The first cofactor is the rest of the seed and the other three
are taken from the shifts of q, p, r respectively. -/
theorem fork_bound {a p q r u v d e i j k D : ℕ}
    (ha : 5 ≤ a) (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hr3 : 3 ≤ r)
    (hu : 2^a+1 = q*u) (hv : 1+q = 2^k*(p*r*v))
    (hd : 1+p = 2^i*d) (he : 1+r = 2^j*e)
    (hD : u*v*d*e ≤ D) : min p r ≤ max 3 ((D+1)*D) := by
  have h32 : 32 ≤ (2:ℕ)^a := by
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha
  have hu0 : 0 < u := by by_contra! h; rw [show u = 0 by omega,mul_zero] at hu; omega
  have hv0 : 0 < v := by by_contra! h; rw [show v = 0 by omega,mul_zero,mul_zero] at hv; omega
  have hd0 : 0 < d := by by_contra! h; rw [show d = 0 by omega,mul_zero] at hd; omega
  have he0 : 0 < e := by by_contra! h; rw [show e = 0 by omega,mul_zero] at he; omega
  have hqle : q ≤ 2^a+1 := hu.symm ▸ Nat.le_mul_of_pos_right _ hu0
  have hpr : p*r ≤ 1+q := by
    rw [hv]
    exact (Nat.le_mul_of_pos_right _ hv0).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  have hpq : 1+p ≤ 2^a := by nlinarith
  have hq3 : 3 < q := by nlinarith
  have hk : 2^k ≤ (2:ℕ)^a := by
    have hl : 3 ≤ p*r*v :=
      hp3.trans ((Nat.le_mul_of_pos_right _ hr.pos).trans (Nat.le_mul_of_pos_right _ hv0))
    nlinarith [Nat.mul_le_mul_left (2^k) hl]
  let W := 2^k * (u*v)
  have hw : p*r*W = 2^a+(1+u) := by
    calc
      _ = (2^k*(p*r*v))*u := by dsimp [W]; ac_rfl
      _ = _ := by rw [← hv,add_mul,one_mul,← hu]; omega
  have hku : 2^k ≤ 1+u := by
    apply Nat.le_of_dvd (by omega)
    apply (Nat.dvd_add_iff_right (binary_dvd hk)).mpr
    rw [← hw]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have huv : u*v ≤ D :=
    le_trans (Nat.le_mul_of_pos_right _ hd0) ((Nat.le_mul_of_pos_right _ he0).trans hD)
  have hud := (Nat.le_mul_of_pos_right _ hv0).trans huv
  let m := 2^(min i j)
  have hm1 : m ∣ 1+p := by
    rw [hd]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (min_le_left i j)) _
  have hm2 : m ∣ 1+r := by
    rw [he]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (min_le_right i j)) _
  have hma : m ∣ 2^a :=
    binary_dvd ((Nat.le_of_dvd (by omega) hm1).trans hpq)
  have hmod : p*r ≡ 1 [MOD m] := by
    apply Nat.ModEq.add_right_cancel' r
    rw [show p*r+r=(1+p)*r by ring]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hm1 r)).trans
      (Nat.modEq_zero_iff_dvd.mpr hm2).symm
  have heq : W ≡ 1+u [MOD m] := by
    have h := (hmod.mul_right W).symm
    rw [one_mul,hw] at h
    exact h.trans (by simpa using (Nat.modEq_zero_iff_dvd.mpr hma).add_right (1+u))
  by_cases hexc : W = 1+u
  · have hu1 : u ∣ 1 := by
      apply (Nat.dvd_add_iff_left (dvd_refl u)).mpr
      rw [← hexc]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have huu := Nat.eq_one_of_dvd_one hu1
    rw [huu,mul_one] at hu
    rw [hexc,huu] at hw
    rcases seed_exception hq hq3 hu hw with h|h
    · have hp' := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
      omega
    · have hr' := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hr).mp h
      omega
  have hmW : m ≤ (D+1)*(u*v) := by
    by_contra! h
    apply hexc
    apply heq.eq_of_lt_of_lt
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 2^k ≤ D+1)) h
    exact lt_of_le_of_lt (by omega : 1+u ≤ D+1)
      ((Nat.le_mul_of_pos_right _ (Nat.mul_pos hu0 hv0)).trans_lt h)
  have hm : min p r ≤ m * (d*e) := by
    dsimp [m]
    rcases le_total i j with hij | hji
    · rw [min_eq_left hij,← mul_assoc,← hd]
      exact (min_le_left p r).trans ((by omega : p ≤ 1+p).trans (Nat.le_mul_of_pos_right _ he0))
    rw [min_eq_right hji,mul_comm d e,← mul_assoc,← he]
    exact (min_le_right p r).trans ((by omega : r ≤ 1+r).trans (Nat.le_mul_of_pos_right _ hd0))
  apply le_trans hm
  apply le_trans (Nat.mul_le_mul_right _ hmW)
  apply le_trans _ (le_max_right _ _)
  rw [mul_assoc (D+1),← mul_assoc (u*v)]
  exact Nat.mul_le_mul_left _ hD

/-- Every divisor supported by the fixed core and the remaining primes,
with no large remaining prime as a factor, divides a fixed integer. -/
theorem bounded_remainder {T : Finset ℕ} {B c n : ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hn : n ∣ c*∏ p ∈ T, p)
    (hall : ∀ p ∈ T, p ∣ n → p ≤ B) :
    n ∣ c * ∏ p ∈ Icc 1 B, p := by
  let L := T.filter (fun p => B < p)
  let K := T.filter (fun p => ¬ B < p)
  have hsub : K ⊆ Icc 1 B := by
    intro p hp
    obtain ⟨h,k⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(hT p h).pos,le_of_not_gt k⟩
  have hcop : n.Coprime (∏ p ∈ L, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨h,k⟩ := mem_filter.mp hp
    exact ((hT p h).coprime_iff_not_dvd.mpr (fun hd => k.not_ge (hall p h hd))).symm
  have he : (∏ p ∈ L, p)*(∏ p ∈ K, p) = ∏ p ∈ T, p :=
    prod_filter_mul_prod_filter_not T (fun p => B < p) (fun p => p)
  rw [← he,mul_comm (∏ p ∈ L, p),← mul_assoc] at hn
  exact (hcop.dvd_of_dvd_mul_right hn).trans
    (Nat.mul_dvd_mul_left c (prod_dvd_prod_of_subset K _ _ hsub))

/-- Remove all three distinguished primes from the budget before testing
for a fourth. The core factor is retained with every multiplicity. -/
theorem cancel_fork {S : Finset ℕ} {a c p q r u v : ℕ}
    (hq : q ∈ S) (hp : p ∈ S.erase q) (hr : r ∈ (S.erase q).erase p)
    (hq0 : 0 < q) (hp0 : 0 < p) (hr0 : 0 < r)
    (h : (2^a+1)*(∏ s ∈ S, ordCompl[2] (1+s)) ∣ c*∏ s ∈ S, s)
    (hu : 2^a+1 = q*u) (hv : ordCompl[2] (1+q) = p*r*v) :
    u*v*ordCompl[2] (1+p)*ordCompl[2] (1+r) ∣
      c*∏ s ∈ ((S.erase q).erase p).erase r, s := by
  let f := fun s : ℕ => ordCompl[2] (1+s)
  change (2^a+1)*(∏ s ∈ S, f s) ∣ c*∏ s ∈ S, s at h
  change f q = p*r*v at hv
  rw [hu,← mul_prod_erase S f hq,← mul_prod_erase _ f hp,← mul_prod_erase _ f hr,hv,
    ← mul_prod_erase S (fun s => s) hq,← mul_prod_erase _ (fun s => s) hp,
    ← mul_prod_erase _ (fun s => s) hr] at h
  let T := ((S.erase q).erase p).erase r
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (Nat.mul_pos hq0 hp0) hr0)
  apply dvd_trans _ (dvd_trans h (dvd_of_eq (by ac_rfl)))
  exact ⟨∏ s ∈ T, f s,by dsimp [f,T]; ac_rfl⟩

/-- A large fork forces another large simple prime among the remaining
seed factors, the other children of q, or the children of p and r.
No boundedness assumption is used in this implication. -/
theorem large_fork {a B c p q r : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (hc : Odd c) (hS : ∀ s ∈ S, s.Prime ∧ 3 ≤ s)
    (h : (2^a+1)*(∏ s ∈ S, ordCompl[2] (1+s)) ∣ c*∏ s ∈ S, s)
    (hq : q ∈ S) (hseed : q ∣ 2^a+1)
    (hp : p ∈ S) (hr : r ∈ S) (hne : p ≠ r) (hpr : p*r ∣ 1+q)
    (hbig : let D := c * ∏ t ∈ Icc 1 B, t
            max 3 ((D+1)*D) < min p r) :
    ∃ t ∈ S, t ≠ q ∧ t ≠ p ∧ t ≠ r ∧ B < t ∧
      (t ∣ 2^a+1 ∨ t ∣ 1+q ∨ t ∣ 1+p ∨ t ∣ 1+r) := by
  obtain ⟨pp,p3⟩ := hS p hp
  obtain ⟨rp,r3⟩ := hS r hr
  obtain ⟨qp,q3⟩ := hS q hq
  have hprle := Nat.le_of_dvd (by omega : 0 < 1+q) hpr
  have hp' : p ∈ S.erase q := mem_erase.mpr ⟨by nlinarith,hp⟩
  have hr' : r ∈ (S.erase q).erase p :=
    mem_erase.mpr ⟨hne.symm,mem_erase.mpr ⟨by nlinarith,hr⟩⟩
  have hcop : Nat.Coprime (p*r) 2 :=
    Nat.coprime_two_right.mpr ((pp.odd_of_ne_two (by omega)).mul (rp.odd_of_ne_two (by omega)))
  have hov : p*r ∣ ordCompl[2] (1+q) := by
    apply (hcop.pow_right ((1+q).factorization 2)).dvd_of_dvd_mul_left
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact hpr
  obtain ⟨u,hu⟩ := hseed
  obtain ⟨v,hv⟩ := hov
  have hv' : 1+q = 2^((1+q).factorization 2)*(p*r*v) := by
    rw [← hv]
    exact (Nat.ordProj_mul_ordCompl_eq_self (1+q) 2).symm
  have hn := cancel_fork hq hp' hr' qp.pos pp.pos rp.pos h hu hv
  let T := ((S.erase q).erase p).erase r
  have hT : ∀ t ∈ T, t ∈ S := fun t ht =>
    mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase ht))
  by_contra hno
  have hrem := bounded_remainder (B := B) (T := T) (fun t ht => (hS t (hT t ht)).1) hn
  have hsmall : u*v*ordCompl[2] (1+p)*ordCompl[2] (1+r) ∣ c * ∏ t ∈ Icc 1 B, t := by
    apply hrem
    intro t ht hd
    by_contra! hlarge
    apply hno
    have htS := hT t ht
    obtain ⟨htr,ht⟩ := mem_erase.mp ht
    obtain ⟨htp,ht⟩ := mem_erase.mp ht
    obtain ⟨htq,_⟩ := mem_erase.mp ht
    refine ⟨t,htS,htq,htp,htr,hlarge,?_⟩
    have htprime := (hS t htS).1
    rcases htprime.dvd_mul.mp hd with hd|hd
    · rcases htprime.dvd_mul.mp hd with hd|hd
      · rcases htprime.dvd_mul.mp hd with hd|hd
        · exact Or.inl (hu.symm ▸ dvd_mul_of_dvd_right hd q)
        right; left
        rw [hv']
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _
      exact Or.inr (Or.inr (Or.inl (hd.trans (Nat.ordCompl_dvd (1+p) 2))))
    exact Or.inr (Or.inr (Or.inr (hd.trans (Nat.ordCompl_dvd (1+r) 2))))
  have hpos : 0 < c * ∏ t ∈ Icc 1 B, t :=
    Nat.mul_pos hc.pos (prod_pos fun t ht => (mem_Icc.mp ht).1)
  exact hbig.not_ge (fork_bound ha pp rp qp p3 r3 hu hv'
    (Nat.ordProj_mul_ordCompl_eq_self (1+p) 2).symm
    (Nat.ordProj_mul_ordCompl_eq_self (1+r) 2).symm
    (Nat.le_of_dvd hpos hsmall))

/-- A second prime in the binary seed. -/
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 3 ≤ c.factorization p) →
    (∀ z ∈ c.primeFactors, ∀ q t : ℕ, q.Prime → t.Prime → q ≠ 2 → t ≠ 2 →
      q ∣ 1 + z ^ c.factorization z → (t ^ 2 ∣ 1 + z ^ c.factorization z ∨ t ^ 2 ∣ 1 + q) → q ∣ c ∨ t ∣ c) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      S.card ≤ a + 1 →
      ∀ q ∈ S, q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        p * r ∣ 1 + q →
        ∀ t ∈ S, t ≠ q → t ≠ p → t ≠ r → t ∣ 2 ^ a + 1 → min (min p r) t ≤ B

/-- A third child of the same root. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 3 ≤ c.factorization p) →
    (∀ z ∈ c.primeFactors, ∀ q t : ℕ, q.Prime → t.Prime → q ≠ 2 → t ≠ 2 →
      q ∣ 1 + z ^ c.factorization z → (t ^ 2 ∣ 1 + z ^ c.factorization z ∨ t ^ 2 ∣ 1 + q) → q ∣ c ∨ t ∣ c) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      S.card ≤ a + 1 →
      ∀ q ∈ S, q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        p * r ∣ 1 + q →
        ∀ t ∈ S, t ≠ q → t ≠ p → t ≠ r → t ∣ 1 + q → min (min p r) t ≤ B

/-- A grandchild through either of the first two children. -/
def H3 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 3 ≤ c.factorization p) →
    (∀ z ∈ c.primeFactors, ∀ q t : ℕ, q.Prime → t.Prime → q ≠ 2 → t ≠ 2 →
      q ∣ 1 + z ^ c.factorization z → (t ^ 2 ∣ 1 + z ^ c.factorization z ∨ t ^ 2 ∣ 1 + q) → q ∣ c ∨ t ∣ c) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      S.card ≤ a + 1 →
      ∀ q ∈ S, q ∣ 2 ^ a + 1 → ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
        p * r ∣ 1 + q →
        ∀ t ∈ S, t ≠ q → t ≠ p → t ≠ r → (t ∣ 1 + p ∨ t ∣ 1 + r) → min (min p r) t ≤ B

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R4_H1_R1.H2 := by
  intro h1 h2 h3 c hc hpower hdiv
  obtain ⟨B₁,h1⟩ := h1 c hc hpower hdiv
  obtain ⟨B₂,h2⟩ := h2 c hc hpower hdiv
  obtain ⟨B₃,h3⟩ := h3 c hc hpower hdiv
  let B := max B₁ (max B₂ B₃)
  let D := c * ∏ t ∈ Icc 1 B, t
  refine ⟨max B (max 3 ((D+1)*D)),?_⟩
  intro a S b u ha h4 hI hS heq hcard q hq hqseed p r hp hr hpS hrS hne hpr
  by_contra! hlarge
  have hbudget := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility
    (show 0 < a by omega) hc S heq
  have hS' : ∀ s ∈ S, s.Prime ∧ 3 ≤ s :=
    fun s hs => ⟨(hS s hs).1,(mem_Icc.mp (hI hs)).1⟩
  obtain ⟨t,ht,htq,htp,htr,htB,hcase⟩ := large_fork (B := B) ha hc hS' hbudget hq
    hqseed hpS hrS hne hpr (lt_of_le_of_lt (le_max_right B _) hlarge)
  have hmin : B < min (min p r) t :=
    lt_min (lt_of_le_of_lt (le_max_left _ _) hlarge) htB
  dsimp [B] at hmin
  rcases hcase with h|h|h
  · have := h1 a S ha h4 hI hS heq hcard q hq hqseed p r hp hr hpS hrS hne hpr t ht htq htp htr h
    omega
  · have := h2 a S ha h4 hI hS heq hcard q hq hqseed p r hp hr hpS hrS hne hpr t ht htq htp htr h
    omega
  have := h3 a S ha h4 hI hS heq hcard q hq hqseed p r hp hr hpS hrS hne hpr t ht htq htp htr h
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R4_H1_R1_H2_R1
