import OMAReductions.R_oeis_a069056_R1_H1_R2

/-! A bounded prime-support closure, its stabilization and the explicit witness. The integer product formula and prime-divisor bridge follow @floleuerer, PR 122457. The forward iteration and two-adic upper bound follow @kasugan0-haruka. -/
namespace OMA.R_oeis_a069056_R1_H1_R2

section
open Finset

def step (c : ℕ) (P : Finset ℕ) := P ∪ P.biUnion (fun p => (p^c-1).primeFactors)
def orbit (c i : ℕ) : Finset ℕ := (step c)^[i] {2}
def weight (c : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (p^c-1)
def rad (P : Finset ℕ) := ∏ p ∈ P, p
def actual (c n : ℕ) : Prop :=
  1 < n ∧ n%4=2 ∧ (∀ k : ℕ, n ≠ 2^k) ∧ OMA.S_oeis_a069056.S c n ∣ (n:ℤ)^c

theorem succ_orbit (c i : ℕ) : orbit c (i+1)=step c (orbit c i) := Function.iterate_succ_apply' ..
theorem grow (c i : ℕ) : orbit c i ⊆ orbit c (i+1) := by
  rw [succ_orbit]
  exact subset_union_left
theorem contained (c : ℕ) : Monotone (orbit c) := monotone_nat_of_le_succ (grow c)
theorem has_two (c i : ℕ) : 2 ∈ orbit c i := (contained c (Nat.zero_le i)) (by simp [orbit])
theorem primes (c i : ℕ) : ∀ p∈orbit c i, p.Prime := by
  induction i with
  | zero => simpa [orbit] using Nat.prime_two
  | succ i ih =>
    intro p hp
    rw [succ_orbit] at hp
    rcases mem_union.mp hp with h|h
    · exact ih p h
    · obtain ⟨_,_,hm⟩ := mem_biUnion.mp h
      exact Nat.prime_of_mem_primeFactors hm

theorem weight_pos {c : ℕ} (hc : 0<c) {P : Finset ℕ} (pp : ∀ p∈P, p.Prime) : 0 < weight c P := by
  exact Finset.prod_pos fun p hp => by have := one_lt_pow₀ (pp p hp).one_lt hc.ne';omega

theorem budget_card {c : ℕ} {P : Finset ℕ} (pp : ∀ p∈P,p.Prime) (two : 2∈P)
    (ok : ¬2^(c+1) ∣ weight c P) : P.card ≤ c+1 := by
  let O := P.erase 2
  have each : ∀ p∈O, 2 ∣ p^c-1 := by
    intro p hp
    obtain ⟨ne,mem⟩ := mem_erase.mp hp
    obtain ⟨k,hk⟩ := ((pp p mem).odd_of_ne_two ne).pow (n:=c)
    exact ⟨k,by omega⟩
  have ev := Finset.prod_dvd_prod_of_dvd (s:=O) (fun _ => 2) (fun p => p^c-1) each
  rw [prod_const] at ev
  have enough := ev.trans (Finset.prod_dvd_prod_of_subset O P (fun p => p^c-1) (erase_subset 2 P))
  have size : O.card = P.card-1 := card_erase_of_mem two
  by_contra! h
  exact ok ((pow_dvd_pow 2 (by omega : c+1 ≤ O.card)).trans enough)

theorem stabilized {c : ℕ} (ok : ¬2^(c+1) ∣ weight c (orbit c (c+1))) :
    ∃ i ≤ c, orbit c i = step c (orbit c i) := by
  classical
  have maxcard := budget_card (primes c (c+1)) (has_two c (c+1)) ok
  by_contra! bad
  have inc (i : ℕ) (hi : i≤c) : (orbit c i).card < (orbit c (i+1)).card := by
    apply card_lt_card
    exact (grow c i).ssubset_of_ne (by simpa [succ_orbit] using bad i hi)
  have bound (i : ℕ) (hi : i≤c+1) : i+1 ≤ (orbit c i).card := by
    induction i with
    | zero => simp [orbit]
    | succ i ih =>
      have a := ih (by omega)
      have b := inc i (by omega)
      omega
  have := bound (c+1) le_rfl
  omega

theorem persists {c i : ℕ} (eq : orbit c i = step c (orbit c i)) (k : ℕ) :
    orbit c (i+k)=orbit c i := by
  induction k with
  | zero => simp
  | succ k ih => rw [←Nat.add_assoc,succ_orbit,ih,←eq]

theorem closed_final {c : ℕ} (ok : ¬2^(c+1) ∣ weight c (orbit c (c+1))) :
    step c (orbit c (c+1))=orbit c (c+1) := by
  obtain ⟨i,hi,eq⟩ := stabilized ok
  have stable := persists eq (c+1-i)
  rw [show i+(c+1-i)=c+1 by omega] at stable
  rw [stable,←eq]
end

section
open Finset ArithmeticFunction

/- The Möbius product and closure lemma are due to @floleuerer, PR 122457. -/
theorem product_formula (c n : ℕ) (hn : n ≠ 0) :
    OMA.S_oeis_a069056.S c n = ∏ p ∈ n.primeFactors, (1 - (p : ℤ) ^ c) := by
  set g : ArithmeticFunction ℤ := pmul (moebius : ArithmeticFunction ℤ) (pow c : ArithmeticFunction ℤ)
  have hg : g.IsMultiplicative := isMultiplicative_moebius.intCast.pmul isMultiplicative_pow.natCast
  have hS : OMA.S_oeis_a069056.S c n = ((zeta : ArithmeticFunction ℤ) * g) n := by
    rw [coe_zeta_mul_apply]
    unfold OMA.S_oeis_a069056.S
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    simp [g, pmul_apply, natCoe_apply, pow_apply, hd0, mul_comm]
  have hm : ((zeta : ArithmeticFunction ℤ) * g).IsMultiplicative := isMultiplicative_zeta.natCast.mul hg
  rw [hS, hm.multiplicative_factorization _ hn, Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_congr rfl fun p hp => ?_
  have pp := Nat.prime_of_mem_primeFactors hp
  have hk : 1 ≤ n.factorization p := (pp.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, hk'⟩ : ∃ k, n.factorization p = k + 1 := ⟨_, (Nat.sub_add_cancel hk).symm⟩
  rw [hk', coe_zeta_mul_apply, Nat.sum_divisors_prime_pow pp, Finset.sum_range_succ',
    Finset.sum_range_succ']
  have hz : ∀ i ∈ Finset.range k, g (p ^ (i + 1 + 1)) = 0 := by
    intro i _
    simp [g, pmul_apply, moebius_apply_prime_pow pp (by omega : i + 1 + 1 ≠ 0)]
  rw [Finset.sum_eq_zero hz]
  simp [g, pmul_apply, natCoe_apply, pow_apply, moebius_apply_prime pp, pp.ne_zero]
  ring

theorem bridge {c n p r : ℕ} (hn : n ≠ 0) (hdiv : OMA.S_oeis_a069056.S c n ∣ (n : ℤ) ^ c)
    (hp : p ∈ n.primeFactors) (hr : r.Prime) (hrp : r ∣ p ^ c - 1) : r ∣ n := by
  have h1 : (1 - (p : ℤ) ^ c) ∣ (n : ℤ) ^ c :=
    (Finset.dvd_prod_of_mem _ hp).trans ((product_formula c n hn) ▸ hdiv)
  have hp1 : 1 ≤ p ^ c := Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  have h3 : ((p ^ c - 1 : ℕ) : ℤ) = (p : ℤ) ^ c - 1 := by push_cast [Nat.cast_sub hp1]; ring
  have h4 : (r : ℤ) ∣ 1 - (p : ℤ) ^ c := by
    rw [show 1 - (p : ℤ) ^ c = -((p : ℤ) ^ c - 1) by ring, dvd_neg, ← h3]
    exact_mod_cast hrp
  have h2 : (r : ℤ) ∣ (n : ℤ) ^ c := h4.trans h1
  exact Int.natCast_dvd_natCast.mp (Int.Prime.dvd_pow' hr h2)



/- The two-adic upper bound is due to @kasugan0-haruka. -/
theorem noExtraTwo (n c : ℕ) (hn : n % 4 = 2) : ¬ 2 ^ (c + 1) ∣ n ^ c := by
  have he : n = 2 * (2 * (n / 4) + 1) := by omega
  intro h
  conv at h => rhs; rw [he, mul_pow]
  rw [pow_succ] at h
  have hdiv : 2 ∣ (2 * (n / 4) + 1) ^ c := (Nat.mul_dvd_mul_iff_left (by positivity)).mp h
  have := Nat.prime_two.dvd_of_dvd_pow hdiv
  omega


theorem divisibility {c n : ℕ} (hn : n≠0) :
    OMA.S_oeis_a069056.S c n ∣ (n:ℤ)^c ↔ weight c n.primeFactors ∣ n^c := by
  rw [product_formula c n hn,←Int.natAbs_dvd_natAbs]
  change Int.natAbsHom (∏ p ∈ n.primeFactors, (1-(p:ℤ)^c)) ∣ _ ↔ _
  rw [map_prod]
  have norm (p : ℕ) (hp : p∈n.primeFactors) :
      Int.natAbsHom (1-(p:ℤ)^c)=p^c-1 := by
    change (1-(p:ℤ)^c).natAbs=_
    rw [←Int.natAbs_neg,neg_sub]
    have pos := Nat.one_le_pow c p (Nat.prime_of_mem_primeFactors hp).pos
    have cast : (p:ℤ)^c-1=((p^c-1:ℕ):ℤ) := by rw [Nat.cast_sub pos];simp
    rw [cast]
    rfl
  simp only [prod_congr rfl norm,Int.natAbs_pow,Int.natAbs_natCast,weight]

theorem necessary {c n : ℕ} (witness : actual c n) :
    ¬ 2^(c+1) ∣ weight c (orbit c (c+1)) := by
  obtain ⟨hn,mod,_,dvd⟩ := witness
  have nz : n≠0 := by omega
  have seed : 2∈n.primeFactors := Nat.prime_two.mem_primeFactors (by omega) nz
  have sub (i : ℕ) : orbit c i ⊆ n.primeFactors := by
    induction i with
    | zero => simpa [orbit] using seed
    | succ i ih =>
      rw [succ_orbit]
      intro q hq
      rcases mem_union.mp hq with h|h
      · exact ih h
      · obtain ⟨p,hp,hq⟩ := mem_biUnion.mp h
        have pr := Nat.prime_of_mem_primeFactors hq
        exact pr.mem_primeFactors (bridge nz dvd (ih hp) pr (Nat.dvd_of_mem_primeFactors hq)) nz
  have full := (divisibility nz).mp dvd
  have part := Finset.prod_dvd_prod_of_subset (orbit c (c+1)) n.primeFactors (fun p => p^c-1) (sub _)
  exact fun high => noExtraTwo n c mod (high.trans (part.trans full))
end

section
open Finset

def oddWeight (c : ℕ) (P : Finset ℕ) := ordCompl[2] (weight c P)
def build (c : ℕ) (P : Finset ℕ) := rad P * oddWeight c P

theorem odd_member {c : ℕ} (hc : 2 < c) {P : Finset ℕ} (two : 2∈P)
    (closed : step c P=P) : ∃ q∈P, q≠2 := by
  have big : 8 ≤ 2^c := (show 2^3 ≤ 2^c from Nat.pow_le_pow_right (by decide) hc)
  obtain ⟨q,pp,dvd⟩ := Nat.exists_prime_and_dvd (by omega : 2^c-1≠1)
  have mem : q∈(2^c-1).primeFactors := pp.mem_primeFactors dvd (by omega)
  have hp : q∈step c P := mem_union_right _ (mem_biUnion.mpr ⟨2,two,mem⟩)
  rw [closed] at hp
  refine ⟨q,hp,?_⟩
  rintro rfl
  have even : 2∣2^c := dvd_pow_self _ (by omega)
  omega

theorem realize {c : ℕ} (hc : 2 < c) {P : Finset ℕ} (pp : ∀ p∈P, p.Prime)
    (two : 2∈P) (closed : step c P = P) (budget : ¬2^(c+1) ∣ weight c P) :
    (build c P).primeFactors=P ∧ actual c (build c P) := by
  let F := weight c P
  let O := oddWeight c P
  let B := P.erase 2
  let Z := rad B
  let n := build c P
  have Fpos : 0<F := weight_pos (by omega) pp
  have Opos : 0<O := Nat.ordCompl_pos 2 Fpos.ne'
  have oddO : ¬2∣O := Nat.not_dvd_ordCompl Nat.prime_two Fpos.ne'
  have oddZ : ¬2∣Z := by
    intro hd
    obtain ⟨p,hp,d⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp hd
    obtain ⟨ne,mem⟩ := mem_erase.mp hp
    exact ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (pp p mem)).mp d).symm
  have prod : rad P=2*Z := by
    have eq := Finset.prod_erase_mul P id two
    simpa [rad,Z,B,mul_comm] using eq.symm
  have fact : n=2*(Z*O) := by
    change rad P*O=_
    rw [prod,mul_assoc]
  have oddZO : ¬2∣Z*O := fun h => (Nat.prime_two.dvd_mul.mp h).elim oddZ oddO
  have nmod : n%4=2 := by omega
  have npos : 1<n := by omega
  have radpos : 0 < rad P := Finset.prod_pos fun p hp => (pp p hp).pos
  have sub : O.primeFactors ⊆ P := by
    intro q hq
    have qp := Nat.prime_of_mem_primeFactors hq
    have d := (Nat.dvd_of_mem_primeFactors hq).trans (Nat.ordCompl_dvd F 2)
    obtain ⟨p,hp,div⟩ := (qp.prime.dvd_finsetProd_iff (fun x => x^c-1)).mp d
    have pos := one_lt_pow₀ (pp p hp).one_lt (by omega : c≠0)
    have mem := qp.mem_primeFactors div (by omega)
    rw [←closed]
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem⟩)
  have supp : n.primeFactors=P := by
    change (rad P*O).primeFactors=P
    rw [Nat.primeFactors_mul radpos.ne' Opos.ne']
    change (∏ p∈P,p).primeFactors ∪ O.primeFactors=P
    rw [Nat.primeFactors_prod pp,union_eq_left.mpr sub]
  have low : F.factorization 2 ≤ c := by
    by_contra! large
    exact budget ((pow_dvd_pow 2 large).trans (Nat.ordProj_dvd F 2))
  have natdvd : F ∣ n^c := by
    rw [fact,mul_pow]
    have a : 2^(F.factorization 2) ∣ 2^c := pow_dvd_pow _ low
    have b : O ∣ (Z*O)^c := (dvd_mul_left O Z).trans (dvd_pow_self _ (by omega))
    have factF : 2^(F.factorization 2)*O=F := Nat.ordProj_mul_ordCompl_eq_self F 2
    rw [←factF]
    exact Nat.mul_dvd_mul a b
  obtain ⟨q,hq,qne⟩ := odd_member hc two closed
  have np : ∀ k : ℕ, n≠2^k := by
    intro k eq
    have qprime := pp q hq
    have div := Nat.dvd_of_mem_primeFactors (supp.symm ▸ hq)
    rw [eq] at div
    exact qne ((Nat.prime_dvd_prime_iff_eq qprime Nat.prime_two).mp (qprime.dvd_of_dvd_pow div))
  refine ⟨supp,npos,nmod,np,(divisibility (by omega : n≠0)).mpr ?_⟩
  rwa [supp]

/-- Exactly which prime sets occur as supports of counterexamples for a fixed exponent. -/
theorem support_iff {c : ℕ} (hc : 2 < c) (P : Finset ℕ) :
    (∃ n, actual c n ∧ n.primeFactors=P) ↔
      (∀ p∈P, p.Prime) ∧ 2∈P ∧ step c P=P ∧ ¬2^(c+1) ∣ weight c P := by
  constructor
  · rintro ⟨n,⟨hn,mod,_,dv⟩,rfl⟩
    have nz : n≠0 := by omega
    refine ⟨fun _ hp => Nat.prime_of_mem_primeFactors hp,
      Nat.prime_two.mem_primeFactors (by omega) nz,?_,?_⟩
    · apply Subset.antisymm _ subset_union_left
      intro q hq
      rcases mem_union.mp hq with h|h
      · exact h
      · obtain ⟨p,hp,mem⟩ := mem_biUnion.mp h
        have qp := Nat.prime_of_mem_primeFactors mem
        exact qp.mem_primeFactors (bridge nz dv hp qp (Nat.dvd_of_mem_primeFactors mem)) nz
    · exact fun high => noExtraTwo n c mod (high.trans ((divisibility nz).mp dv))
  · rintro ⟨pp,two,cl,ok⟩
    obtain ⟨supp,witness⟩ := realize hc pp two cl ok
    exact ⟨_,witness,supp⟩

theorem criterion : H2 := by
  intro c hc
  change (¬ 2^(c+1) ∣ weight c (orbit c (c+1))) ↔ ∃ n, actual c n
  constructor
  · intro h
    exact ⟨_,(realize hc (primes c (c+1)) (has_two c (c+1)) (closed_final h) h).2⟩
  · rintro ⟨n,w⟩
    exact necessary w

/-- A single prefix above budget rules out every witness at this exponent. -/
theorem early_excess {c i : ℕ} (hi : i≤c+1) (excess : 2^(c+1) ∣ weight c (orbit c i)) :
    ∀ n, ¬ actual c n := by
  intro n w
  have div := Finset.prod_dvd_prod_of_subset (orbit c i) (orbit c (c+1))
    (fun p => p^c-1) (contained c hi)
  exact necessary w (excess.trans div)

/-- A stable prefix below budget already gives a canonical witness with that support. -/
theorem early_stable {c i : ℕ} (hc : 2 < c) (eq : orbit c i=orbit c (i+1))
    (ok : ¬2^(c+1) ∣ weight c (orbit c i)) :
    (build c (orbit c i)).primeFactors = orbit c i ∧ actual c (build c (orbit c i)) := by
  rw [succ_orbit] at eq
  exact realize hc (primes c i) (has_two c i) eq.symm ok

theorem obstruction_iff : H1 ↔ OMA.R_oeis_a069056_R1.H1 := by
  refine ⟨fun h => main h criterion,?_⟩
  intro all c hc
  by_contra bad
  obtain ⟨n,hn,mod,np,dvd⟩ := (criterion c hc).mp bad
  exact all c n hc hn mod np dvd
end

end OMA.R_oeis_a069056_R1_H1_R2

theorem OMA.solution : OMA.R_oeis_a069056_R1_H1_R2.H2 := OMA.R_oeis_a069056_R1_H1_R2.criterion
