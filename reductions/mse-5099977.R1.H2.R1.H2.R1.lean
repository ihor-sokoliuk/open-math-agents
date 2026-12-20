import OMAReductions.R_mse_5099977_R1_H2_R1

/-!
# Prime progression discrepancies for n+k and nk+1

Choose the prime p=n+k in the half-open interval (n,2n]. At primes q≤n
which divide neither n nor n²−1, compositeness of the second term forbids
one reduced residue. The intersection for a squarefree product of such
primes is also a single reduced residue. The sieve may use any subset.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_mse_5099977_R1_H2_R1_H2_R1
open Finset

/-- A split-point criterion for the prime counts. The signed discrepancies
and the unsieved-prime charge must together fall short of the local product. -/
def H1 : Prop := ∀ n : ℕ, 1150 < n → ¬ (n+1).Prime →
  let P := (Ioc n (2*n)).filter Nat.Prime
  let S := (Icc 2 n).filter (fun q => q.Prime ∧ ¬q ∣ n ∧ ¬q ∣ n^2-1)
  let A (d : ℕ) : ℚ := (P.filter (fun p => n*p ≡ n^2-1 [MOD d])).card
  let w (q : ℕ) : ℚ := ((q : ℚ)-1)⁻¹
  ∃ R ⊆ S, (∑ q ∈ S \ R, ∑ T ∈ R.powerset, (-1:ℚ)^T.card*A (q*(∏ r ∈ T, r))) +
    (∑ T ∈ R.powerset, (-1:ℚ)^T.card *
      ((P.card : ℚ)*(∏ q ∈ T, w q)-A (∏ q ∈ T, q))) <
    (P.card : ℚ)*∏ q ∈ R, (1-w q)

/-- Exact accounting on the sieved primes, a union bound on the remaining
ones, and equality when all eligible primes are sieved. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n →
  let P := (Ioc n (2*n)).filter Nat.Prime
  let S := (Icc 2 n).filter (fun q => q.Prime ∧ ¬q ∣ n ∧ ¬q ∣ n^2-1)
  let A (d : ℕ) : ℚ := (P.filter (fun p => n*p ≡ n^2-1 [MOD d])).card
  let w (q : ℕ) : ℚ := ((q : ℚ)-1)⁻¹
  let G : ℚ := (P.filter (fun p => (n*(p-n)+1).Prime)).card
  ∀ R ⊆ S,
    let L := (P.card : ℚ)*(∏ q ∈ R, (1-w q)) -
      (∑ T ∈ R.powerset, (-1:ℚ)^T.card *
        ((P.card : ℚ)*(∏ q ∈ T, w q)-A (∏ q ∈ T, q))) - (∑ q ∈ S \ R, ∑ T ∈ R.powerset, (-1:ℚ)^T.card*A (q*(∏ r ∈ T, r)))
    L ≤ G ∧ (R=S → L=G)

/-- Simultaneous congruences modulo distinct primes give one congruence
modulo their product. Adapted from our A087942 R1.H2.R2 sieve proof. -/
theorem prime_product {x y : ℕ} (T : Finset ℕ) (primes : ∀ q ∈ T, q.Prime) :
    (x ≡ y [MOD ∏ q ∈ T, q]) ↔ ∀ q ∈ T, x ≡ y [MOD q] := by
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

/-- A composite modulus coprime to both coefficients has a unique
forbidden residue, and that residue is a unit. Includes modulus one. -/
theorem unit_residue {n d : ℕ} (hd : 0 < d) (num : n.Coprime d)
    (rhs : (n^2-1).Coprime d) :
    ∃! a : ℕ, a < d ∧ a.Coprime d ∧ ∀ p : ℕ, n*p ≡ n^2-1 [MOD d] ↔ p ≡ a [MOD d] := by
  let : NeZero d := ⟨hd.ne'⟩
  let u := ZMod.unitOfCoprime n num
  let v := ZMod.unitOfCoprime (n^2-1) rhs
  let e : (ZMod d)ˣ := u⁻¹*v
  let a := (e : ZMod d).val
  have av : (a : ZMod d)=(e : ZMod d) := ZMod.natCast_zmod_val _
  have good : a.Coprime d := (ZMod.isUnit_iff_coprime a d).mp (av ▸ e.isUnit)
  have hit (p : ℕ) : n*p ≡ n^2-1 [MOD d] ↔ p ≡ a [MOD d] := by
    rw [←ZMod.natCast_eq_natCast_iff,←ZMod.natCast_eq_natCast_iff, Nat.cast_mul,av]
    change (u : ZMod d)*(p : ZMod d)=(v : ZMod d) ↔ (p : ZMod d)=((u⁻¹*v : (ZMod d)ˣ) : ZMod d)
    constructor
    · intro h
      rw [Units.val_mul,←h,←mul_assoc]; simp
    · rintro h; rw [h,Units.val_mul,←mul_assoc]; simp
  refine ⟨a,⟨ZMod.val_lt _,good,hit⟩,?_⟩
  rintro b ⟨bl,_,bh⟩
  have occ := (bh b).mpr Nat.ModEq.rfl
  have congr := (hit b).mp occ
  have al : a < d := ZMod.val_lt _
  simpa [Nat.ModEq,Nat.mod_eq_of_lt bl,Nat.mod_eq_of_lt al] using congr

/-- For products of eligible primes, the class in the discrepancy sum is
one of exactly φ(d)=∏(q−1) reduced residues. -/
theorem product_geometry {n : ℕ} (T : Finset ℕ)
    (elig : ∀ q ∈ T, q.Prime ∧ ¬q ∣ n ∧ ¬q ∣ n^2-1) :
    let d := ∏ q ∈ T, q
    Nat.totient d = ∏ q ∈ T, (q-1) ∧
    ∃! a : ℕ, a < d ∧ a.Coprime d ∧ ∀ p : ℕ, n*p ≡ n^2-1 [MOD d] ↔ p ≡ a [MOD d] := by
  dsimp only
  have num : n.Coprime (∏ q ∈ T, q) := Nat.coprime_prod_right_iff.mpr
    (fun q hq => ((elig q hq).1.coprime_iff_not_dvd.mpr (elig q hq).2.1).symm)
  have rhs : (n^2-1).Coprime (∏ q ∈ T, q) := Nat.coprime_prod_right_iff.mpr
    (fun q hq => ((elig q hq).1.coprime_iff_not_dvd.mpr (elig q hq).2.2).symm)
  refine ⟨?_,unit_residue (Finset.prod_pos (fun q hq => (elig q hq).1.pos)) num rhs⟩
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T fresh ih =>
    have pp := (elig p (mem_insert_self _ _)).1
    have eq : p.Coprime (∏ q ∈ T, q) := Nat.coprime_prod_right_iff.mpr (by
      intro q hq
      apply pp.coprime_iff_not_dvd.mpr
      intro dv
      exact fresh (((Nat.prime_dvd_prime_iff_eq pp (elig q (mem_insert_of_mem hq)).1).mp dv) ▸ hq))
    rw [Finset.prod_insert fresh,Finset.prod_insert fresh,Nat.totient_mul eq,Nat.totient_prime pp]
    congr 1
    apply ih (fun q hq => elig q (mem_insert_of_mem hq))
    · exact Nat.coprime_prod_right_iff.mpr (fun q hq => ((elig q (mem_insert_of_mem hq)).1.coprime_iff_not_dvd.mpr (elig q (mem_insert_of_mem hq)).2.1).symm)
    · exact Nat.coprime_prod_right_iff.mpr (fun q hq => ((elig q (mem_insert_of_mem hq)).1.coprime_iff_not_dvd.mpr (elig q (mem_insert_of_mem hq)).2.2).symm)

/-- Count multiples in an interval by subtracting two initial counts. -/
theorem multiples_Ioc (l u d : ℕ) (lu : l ≤ u) :
    ((Ioc l u).filter (fun x => d ∣ x)).card=u/d-l/d := by
  let U := (Ioc 0 u).filter (fun x => d ∣ x)
  let L := (Ioc 0 l).filter (fun x => d ∣ x)
  have sub : L ⊆ U := by
    intro x hx
    obtain ⟨bounds,div⟩ := mem_filter.mp hx
    obtain ⟨pos,le⟩ := mem_Ioc.mp bounds
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos,le.trans lu⟩,div⟩
  have eq : (Ioc l u).filter (fun x => d ∣ x) = U \ L := by
    ext x
    simp only [U,L,mem_sdiff,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨lo,hi⟩,dv⟩
      exact ⟨⟨⟨by omega,hi⟩,dv⟩,fun h => (Nat.not_le_of_gt lo) h.1.2⟩
    · rintro ⟨⟨⟨pos,hi⟩,dv⟩,neg⟩
      refine ⟨⟨?_,hi⟩,dv⟩
      by_contra! le; exact neg ⟨⟨pos,le⟩,dv⟩
  rw [eq,Finset.card_sdiff_of_subset sub]
  exact congrArg₂ (·-·) (Nat.Ioc_filter_dvd_card_eq_div u d) (Nat.Ioc_filter_dvd_card_eq_div l d)

/-- Exact number of integers in the interval hitting one reduced residue.
Restricting to primes gives the corresponding rigorous discrepancy cap. -/
theorem residue_interval {d a : ℕ} (ad : a < d) (n : ℕ) :
    ((Ioc n (2*n)).filter (fun p => p ≡ a [MOD d])).card=
      (2*n+(d-a))/d-(n+(d-a))/d := by
  let shift := d-a
  have base : a+shift=d := by dsimp [shift]; omega
  have cls (p : ℕ) : p ≡ a [MOD d] ↔ d ∣ p+shift := by
    have zero : a+shift ≡ 0 [MOD d] := base ▸ Nat.modulus_modEq_zero
    constructor
    · intro congr
      exact Nat.modEq_zero_iff_dvd.mp ((congr.add_right shift).trans zero)
    · intro div
      exact (((Nat.modEq_zero_iff_dvd.mpr div).trans zero.symm).add_right_cancel' shift)
  have count :
      ((Ioc n (2*n)).filter (fun p => p ≡ a [MOD d])).card=
      ((Ioc (n+shift) (2*n+shift)).filter (fun x => d ∣ x)).card := by
    apply Finset.card_bij (fun x _ => x+shift)
    · intro p hp
      obtain ⟨range,h⟩ := mem_filter.mp hp
      obtain ⟨lo,hi⟩ := mem_Ioc.mp range
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,(cls p).mp h⟩
    · intro x _ y _ eq; omega
    · intro x hx
      obtain ⟨range,h⟩ := mem_filter.mp hx
      obtain ⟨lo,hi⟩ := mem_Ioc.mp range
      have cancel : x-shift+shift=x := by omega
      refine ⟨x-shift,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,(cls _).mpr ?_⟩,cancel⟩
      rwa [cancel]
  exact count.trans (multiples_Ioc _ _ _ (by omega))

/-- A prime progression at any product of active primes contains no more
candidates than the exact floor difference for the unique class. -/
theorem prime_progression_cap {n : ℕ} (T : Finset ℕ)
    (elig : ∀ q ∈ T, q.Prime ∧ ¬q ∣ n ∧ ¬q ∣ n^2-1) :
    let d := ∏ q ∈ T, q
    let P := (Ioc n (2*n)).filter Nat.Prime
    ∃ a < d, a.Coprime d ∧
      (P.filter (fun p => n*p ≡ n^2-1 [MOD d])).card ≤
      (2*n+(d-a))/d-(n+(d-a))/d := by
  intro d P
  obtain ⟨a,⟨ad,cop,hit⟩,_⟩ := (product_geometry T elig).2
  refine ⟨a,ad,cop,?_⟩
  rw [←residue_interval ad n]
  apply card_le_card
  intro p hp
  obtain ⟨mem,cls⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨(mem_filter.mp mem).1,(hit p).mp cls⟩

theorem divisor_class {n p q : ℕ} (hn : 2 ≤ n) (np : n ≤ p) :
    q ∣ n*(p-n)+1 ↔ n*p ≡ n^2-1 [MOD q] := by
  have sq : 1 ≤ n*n := by nlinarith
  have nn := Nat.mul_le_mul_left n np
  have eq : n*p=(n*(p-n)+1)+(n^2-1) := by rw [Nat.mul_sub,pow_two]; omega
  rw [eq,Nat.add_modEq_right_iff]

/-- For n<p≤2n, the tested number is in (n,n²+1]. Every composite has a
prime divisor at most n, and none of its prime divisors at most n can divide
n(n²−1). -/
theorem prime_iff_avoids {n p : ℕ} (hn : 2 ≤ n) (np : n < p) (bound : p ≤ 2*n) (pp : p.Prime) :
    (n*(p-n)+1).Prime ↔
    ∀ q ∈ (Icc 2 n).filter (fun q => q.Prime ∧ ¬q ∣ n ∧ ¬q ∣ n^2-1), ¬ n*p ≡ n^2-1 [MOD q] := by
  let c := n*(p-n)+1
  have kpos : 1 ≤ p-n := by omega
  have kl : p-n ≤ n := by omega
  have lower : n < c := by
    have h := Nat.mul_le_mul_left n kpos
    dsimp [c]; omega
  have upper : c ≤ n^2+1 := by
    have h := Nat.mul_le_mul_left n kl
    dsimp [c]; rw [pow_two]; omega
  constructor
  · intro prime q hq cls
    obtain ⟨range,qp,_,_⟩ := mem_filter.mp hq
    have dv := (divisor_class hn np.le).mpr cls
    have eq := (Nat.prime_dvd_prime_iff_eq qp prime).mp dv
    have := (Finset.mem_Icc.mp range).2
    change q=c at eq; omega
  · intro avoid
    by_contra nprime
    change ¬c.Prime at nprime
    let q := c.minFac
    have qp : q.Prime := Nat.minFac_prime (by omega)
    have dv : q ∣ c := Nat.minFac_dvd c
    have sq := Nat.minFac_sq_le_self (by omega : 0 < c) nprime
    change q^2 ≤ c at sq
    have qn : q ≤ n := by
      by_contra! gt
      have bx := Nat.pow_le_pow_left (show n+1 ≤ q by omega) 2
      nlinarith only [sq,upper,bx,hn]
    have free : ¬ q ∣ n := by
      intro hit
      have prod := dvd_mul_of_dvd_left hit (p-n)
      have one : q ∣ 1 := (Nat.dvd_add_iff_right prod).mpr dv
      exact qp.not_dvd_one one
    have rhs : ¬q ∣ n^2-1 := by
      intro hit
      have pr := (divisor_class hn np.le).mp dv
      have total : q ∣ n*p := (pr.dvd_iff (dvd_refl q)).mpr hit
      rcases qp.dvd_mul.mp total with bad|bad
      · exact free bad
      · have eq := (Nat.prime_dvd_prime_iff_eq qp pp).mp bad; omega
    apply avoid q (mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨qp.two_le,qn⟩,qp,free,rhs⟩)
    exact (divisor_class hn np.le).mp dv

/-- Signed squarefree count of the candidates surviving a chosen set R of
eligibility tests. The alternating-sum argument adapts our earlier
A087942 sieve to the linear form n*p. -/
theorem partial_count (n : ℕ) (P R : Finset ℕ) (primes : ∀ q ∈ R, q.Prime) :
    (∑ T ∈ R.powerset, (-1:ℚ)^T.card *
      ((P.filter (fun p => n*p ≡ n^2-1 [MOD ∏ q ∈ T, q])).card : ℚ)) =
    ((P.filter (fun p => ∀ q ∈ R, ¬ n*p ≡ n^2-1 [MOD q])).card : ℚ) := by
  classical
  have ind (f : ℕ → Prop) [DecidablePred f] :
      ((P.filter f).card : ℚ)=∑ p ∈ P, if f p then (1:ℚ) else 0 := by
    rw [←Finset.sum_filter]; simp
  simp_rw [ind,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  let D := R.filter (fun q => n*p ≡ n^2-1 [MOD q])
  have restrict : R.powerset.filter (fun T => n*p ≡ n^2-1 [MOD ∏ q ∈ T, q])=D.powerset := by
    ext T
    simp only [Finset.mem_filter,Finset.mem_powerset]
    constructor
    · rintro ⟨sub,h⟩ q hq
      have all := (prime_product T (fun s hs => primes s (sub hs))).mp h
      exact mem_filter.mpr ⟨sub hq,all q hq⟩
    · intro h
      have sub : T ⊆ R := fun q hq => (mem_filter.mp (h hq)).1
      exact ⟨sub,(prime_product T (fun s hs => primes s (sub hs))).mpr
        (fun q hq => (mem_filter.mp (h hq)).2)⟩
  simp only [mul_ite,mul_one,mul_zero,←Finset.sum_filter,restrict]
  by_cases empty : D=∅
  · have no : ∀ q ∈ R, ¬ n*p ≡ n^2-1 [MOD q] := by
      simpa [D,Finset.filter_eq_empty_iff] using empty
    simp [empty]
    exact no
  · have no : ¬∀ q ∈ R, ¬ n*p ≡ n^2-1 [MOD q] := by
      intro h; exact empty (Finset.filter_eq_empty_iff.mpr h)
    rw [if_neg no]
    exact_mod_cast Finset.sum_powerset_neg_one_pow_card_of_nonempty (Finset.nonempty_iff_ne_empty.mpr empty)

theorem centered_count (n : ℕ) (P R : Finset ℕ) (primes : ∀ q ∈ R, q.Prime) :
    let A (d : ℕ) : ℚ := (P.filter (fun p => n*p ≡ n^2-1 [MOD d])).card
    let w (q : ℕ) : ℚ := ((q:ℚ)-1)⁻¹
    (P.card : ℚ)*(∏ q ∈ R, (1-w q)) -
      (∑ T ∈ R.powerset, (-1:ℚ)^T.card *
        ((P.card : ℚ)*(∏ q ∈ T, w q)-A (∏ q ∈ T, q))) =
    ((P.filter (fun p => ∀ q ∈ R, ¬ n*p ≡ n^2-1 [MOD q])).card : ℚ) := by
  intro A w
  have model : (P.card : ℚ)*(∏ q ∈ R, (1-w q)) =
      ∑ T ∈ R.powerset, (-1:ℚ)^T.card*((P.card : ℚ)*∏ q ∈ T, w q) := by
    rw [Finset.prod_sub (fun _ => (1:ℚ)) w, Finset.mul_sum]
    apply sum_congr rfl
    intro T _
    simp only [prod_const_one,mul_one]
    ring
  rw [model,←Finset.sum_sub_distrib,←partial_count n P R primes]
  apply sum_congr rfl
  intro T _
  change _=(-1:ℚ)^T.card*A (∏ q ∈ T, q)
  ring

/-- The primes 2 and 3 are always inactive. The admissible local product
therefore has strictly positive factors. -/
theorem active_ge_five {n q : ℕ} (hn : 2 ≤ n) (prime : q.Prime) (num : ¬q ∣ n)
    (rhs : ¬q ∣ n^2-1) : 5 ≤ q := by
  have exclude (h : ∀ x : ZMod q, x=0 ∨ x^2=1) : False := by
    rcases h (n : ZMod q) with zero|sq
    · exact num ((ZMod.natCast_eq_zero_iff n q).mp zero)
    · apply rhs
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (show 1 ≤ n^2 by nlinarith),Nat.cast_pow,Nat.cast_one,sq,sub_self]
  have low := prime.two_le
  by_contra! small
  interval_cases q
  · exact exclude (by decide)
  · exact exclude (by decide)
  · exact (by decide : ¬Nat.Prime 4) prime

theorem local_product_pos {n : ℕ} (hn : 2 ≤ n) (R : Finset ℕ)
    (elig : ∀ q ∈ R, q.Prime ∧ ¬q ∣ n ∧ ¬q ∣ n^2-1) :
    0 < ∏ q ∈ R, (1-((q:ℚ)-1)⁻¹) := by
  apply Finset.prod_pos
  intro q hq
  obtain ⟨prime,num,rhs⟩ := elig q hq
  have h : (5:ℚ) ≤ q := by exact_mod_cast active_ge_five hn prime num rhs
  have inv : ((q:ℚ)-1)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr (by linarith)
  linarith

/-- Taking the full sieve makes the open discrepancy criterion necessary
as well as sufficient. -/
theorem comparison_of_target (sieve : H2) (target : OMA.R_mse_5099977_R1_H2_R1.H2) : H1 := by
  intro n big _ P S A w
  obtain ⟨k,lo,hi,pp,prime⟩ := target n big
  have mem : n+k ∈ P.filter (fun p => (n*(p-n)+1).Prime) := by
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,pp⟩,?_⟩
    simpa using prime
  have pos : (0:ℚ) < (P.filter (fun p => (n*(p-n)+1).Prime)).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨_,mem⟩
  have eq := (sieve n (by omega) S Finset.Subset.rfl).2 rfl
  change (P.card : ℚ)*(∏ q ∈ S, (1-w q)) -
    (∑ T ∈ S.powerset, (-1:ℚ)^T.card*((P.card : ℚ)*(∏ q ∈ T, w q)-A (∏ q ∈ T, q))) -
    (∑ q ∈ S \ S, ∑ T ∈ S.powerset, (-1:ℚ)^T.card*A (q*(∏ r ∈ T, r))) = ((P.filter (fun p => (n*(p-n)+1).Prime)).card : ℚ) at eq
  refine ⟨S,Finset.Subset.rfl,?_⟩
  linarith only [eq,pos]

theorem main : H1 → H2 → OMA.R_mse_5099977_R1_H2_R1.H2 := by
  intro compare sieve n big
  by_cases trivial : (n+1).Prime
  · exact ⟨1,by decide,by omega,trivial,by simpa using trivial⟩
  let P := (Ioc n (2*n)).filter Nat.Prime
  let S := (Icc 2 n).filter (fun q => q.Prime ∧ ¬q ∣ n ∧ ¬q ∣ n^2-1)
  let A (d : ℕ) : ℚ := (P.filter (fun p => n*p ≡ n^2-1 [MOD d])).card
  let w (q : ℕ) : ℚ := ((q:ℚ)-1)⁻¹
  obtain ⟨R,sub,h⟩ := compare n big trivial
  have bound := (sieve n (by omega) R sub).1
  change (∑ q ∈ S \ R, ∑ T ∈ R.powerset, (-1:ℚ)^T.card*A (q*(∏ r ∈ T, r))) + (∑ T ∈ R.powerset, (-1:ℚ)^T.card*
      ((P.card : ℚ)*(∏ q ∈ T, w q)-A (∏ q ∈ T, q))) <
    (P.card : ℚ)*∏ q ∈ R, (1-w q) at h
  change (P.card : ℚ)*(∏ q ∈ R, (1-w q)) -
      (∑ T ∈ R.powerset, (-1:ℚ)^T.card*((P.card : ℚ)*(∏ q ∈ T, w q)-A (∏ q ∈ T, q))) -
      (∑ q ∈ S \ R, ∑ T ∈ R.powerset, (-1:ℚ)^T.card*A (q*(∏ r ∈ T, r))) ≤ ((P.filter (fun p => (n*(p-n)+1).Prime)).card : ℚ) at bound
  have pos : (0:ℚ) < (P.filter (fun p => (n*(p-n)+1).Prime)).card := by linarith only [bound,h]
  obtain ⟨p,mem⟩ := Finset.card_pos.mp (show 0 < (P.filter (fun p => (n*(p-n)+1).Prime)).card by exact_mod_cast pos)
  obtain ⟨seed,prime⟩ := mem_filter.mp mem
  obtain ⟨range,pp⟩ := mem_filter.mp seed
  obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp range
  refine ⟨p-n,by omega,by omega,?_,prime⟩
  rwa [Nat.add_sub_of_le lo.le]

end OMA.R_mse_5099977_R1_H2_R1_H2_R1
