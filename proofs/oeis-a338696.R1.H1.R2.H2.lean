import OMAReductions.R_oeis_a338696_R1_H1_R2

/-!
# The prime-factor criterion for positive values of u²+3v²

A box collision produces a short Eisenstein norm for each split prime.
At an inert prime, anisotropy gives descent after dividing both coordinates.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a338696_R1_H1_R2

theorem split_root {p : ℕ} (hp : p.Prime) (h : p % 3 = 1) :
    ∃ t : ZMod p, t^2+t+1=0 := by
  let : Fact p.Prime := ⟨hp⟩
  have dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime hp]
    omega
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card 3 dvd
  let t : ZMod p := g
  have cube : t^3=1 := by
    have hh : g^3=1 := hg ▸ pow_orderOf_eq_one g
    simpa only [t,Units.val_pow_eq_pow_val,Units.val_one] using congrArg Units.val hh
  have ne : t ≠ 1 := by
    intro eq
    have eq' : g=1 := Units.ext eq
    simp [eq'] at hg
  exact ⟨t,(mul_eq_zero.mp (show (t-1)*(t^2+t+1)=0 by linear_combination cube)).resolve_left (sub_ne_zero.mpr ne)⟩

/-- Distinct pairs in the short box collide in the linear form modulo p. -/
theorem short_norm {p : ℕ} (hp : p.Prime) {t : ZMod p} (root : t^2+t+1=0) :
    ∃ a b : ℤ, 0 < a^2+a*b+b^2 ∧ a^2+a*b+b^2 < 3*p ∧ (p:ℤ) ∣ a^2+a*b+b^2 := by
  let : Fact p.Prime := ⟨hp⟩
  let s := p.sqrt
  let f (v : Fin (s+1) × Fin (s+1)) : ZMod p := (v.1.val:ZMod p)-(v.2.val:ZMod p)*t
  have pigeon : Fintype.card (ZMod p) < Fintype.card (Fin (s+1) × Fin (s+1)) := by
    simpa [s,Fintype.card_prod] using Nat.lt_succ_sqrt p
  obtain ⟨v,w,diff,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f pigeon
  let a : ℤ := (v.1.val:ℤ)-w.1.val
  let b : ℤ := (v.2.val:ℤ)-w.2.val
  have nonzero : a≠0 ∨ b≠0 := by
    by_contra! z
    apply diff
    apply Prod.ext <;> apply Fin.ext <;> dsimp [a,b] at z <;> omega
  have bounds : -(s:ℤ) ≤ a ∧ a ≤ s ∧ -(s:ℤ) ≤ b ∧ b ≤ s := by
    dsimp [a,b]
    have := v.1.isLt; have := v.2.isLt; have := w.1.isLt; have := w.2.isLt
    omega
  have square : s*s < p := lt_of_le_of_ne (Nat.sqrt_le p) (fun eq =>
    hp.prime.not_isSquare ⟨s,eq.symm⟩)
  have small : (s:ℤ)*(s:ℤ) < p := by exact_mod_cast square
  have congr : (a:ZMod p)=(b:ZMod p)*t := by
    dsimp [a,b]; push_cast; dsimp [f] at hf
    linear_combination hf
  refine ⟨a,b,?_,?_,?_⟩
  · rcases nonzero with ha|hb
    · nlinarith [sq_pos_of_ne_zero ha,sq_nonneg b,sq_nonneg (a+b)]
    · nlinarith [sq_pos_of_ne_zero hb,sq_nonneg a,sq_nonneg (a+b)]
  · rcases bounds with ⟨al,au,bl,bu⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr au) (show 0 ≤ (s:ℤ)+a by omega),
      mul_nonneg (sub_nonneg.mpr bu) (show 0 ≤ (s:ℤ)+b by omega),sq_nonneg (a-b)]
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [congr]
    linear_combination (b:ZMod p)^2 * root

/-- The Eisenstein norm cannot be 2 modulo 4. -/
theorem eisenstein_ne_two (a b : ℤ) : (a^2+a*b+b^2 : ℤ) % 4 ≠ 2 := by
  intro h
  have hh := (ZMod.intCast_eq_intCast_iff_dvd_sub (a^2+a*b+b^2) 2 4)
  have c : ((a:ZMod 4)^2+(a:ZMod 4)*b+(b:ZMod 4)^2) = 2 := by
    push_cast at hh
    apply hh.mpr
    omega
  exact (show ∀ x y : ZMod 4, x^2+x*y+y^2≠2 by decide) _ _ c

/-- The short norm is p itself. Even norms cannot be twice an odd prime. -/
theorem split_eisenstein {p : ℕ} (hp : p.Prime) (h : p%3=1) :
    ∃ a b : ℤ, (p:ℤ)=a^2+a*b+b^2 := by
  obtain ⟨t,root⟩ := split_root hp h
  obtain ⟨a,b,pos,hi,k,hk⟩ := short_norm hp root
  have hp0 : (0:ℤ)<p := by exact_mod_cast hp.pos
  have kl : 0<k := by by_contra! hh; nlinarith [mul_nonpos_of_nonneg_of_nonpos hp0.le hh]
  have ku : k<3 := by by_contra! hh; nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hh)]
  have odd := hp.odd_of_ne_two (by omega)
  rcases odd with ⟨j,hj⟩
  have hj' : (p:ℤ)=2*(j:ℤ)+1 := by exact_mod_cast hj
  have ne := eisenstein_ne_two a b
  refine ⟨a,b,?_⟩
  interval_cases k <;> omega

/-- An even coordinate gives the diagonal form. When both are odd, use
the equivalent pair (-a,a+b), whose second coordinate is even. -/
theorem diagonalize (a b : ℤ) : ∃ u v : ℤ, a^2+a*b+b^2=u^2+3*v^2 := by
  have even_case (c d : ℤ) (hd : Even d) : ∃ u v : ℤ, c^2+c*d+d^2=u^2+3*v^2 := by
    obtain ⟨v,rfl⟩ := hd
    exact ⟨c+v,v,by ring⟩
  by_cases eb : Even b
  · exact even_case a b eb
  by_cases ea : Even a
  · obtain ⟨u,v,eq⟩ := even_case b a ea
    exact ⟨u,v,by linarith only [eq,mul_comm a b]⟩
  have es : Even (a+b) := by rw [Int.even_iff] at *; omega
  obtain ⟨u,v,eq⟩ := even_case (-a) (a+b) es
  exact ⟨u,v,by linear_combination eq⟩

theorem split_prime {p : ℕ} (hp : p.Prime) (h : p%3=1) :
    ∃ u v : ℤ, (p:ℤ)=u^2+3*v^2 := by
  obtain ⟨a,b,eq⟩ := split_eisenstein hp h
  obtain ⟨u,v,eq'⟩ := diagonalize a b
  exact ⟨u,v,eq.trans eq'⟩

/-- An inert prime has no nonzero isotropic vector for the Eisenstein norm.
This also covers p=2. -/
theorem inert_zero {p : ℕ} (hp : p.Prime) (h : p%3=2) (a b : ZMod p)
    (zero : a^2+a*b+b^2=0) : a=0 ∧ b=0 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases bz : b=0
  · subst b; simp at zero; exact ⟨zero,rfl⟩
  exfalso
  let t := a/b
  have root : t^2+t+1=0 := by dsimp [t]; field_simp; linear_combination zero
  have cube : t^3=1 := by linear_combination (t-1)*root
  have nz : t ≠ 0 := by rintro eq; simp [eq] at cube
  have fermat := ZMod.pow_card_sub_one_eq_one nz
  have hpos := hp.two_le
  have expo : p-1=3*(p/3)+1 := by omega
  rw [expo,pow_succ,pow_mul,cube,one_pow,one_mul] at fermat
  rw [fermat] at root
  have three : ((3:ℕ):ZMod p)=0 := by norm_num at root ⊢; linear_combination root
  have div := (ZMod.natCast_eq_zero_iff 3 p).mp three
  have ep := (Nat.dvd_prime Nat.prime_three).mp div
  omega

/-- Remove two copies of an inert divisor at each step by dividing both
Eisenstein coordinates. -/
theorem norm_even_valuation (m : ℕ) {p : ℕ} (hp : p.Prime) (h : p%3=2)
    (hm : 0 < m) (a b : ℤ) (eq : (m:ℤ)=a^2+a*b+b^2) : Even (m.factorization p) := by
  induction m using Nat.strong_induction_on generalizing a b with
  | h m ih =>
    by_cases d : p ∣ m
    · have zm : ((m:ℕ):ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr d
      have zero : (a:ZMod p)^2+(a:ZMod p)*b+(b:ZMod p)^2=0 := by
        have e := congrArg (fun z : ℤ => (z:ZMod p)) eq
        push_cast at e
        exact e.symm.trans zm
      obtain ⟨za,zb⟩ := inert_zero hp h a b zero
      obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp za
      obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zb
      let k := (x^2+x*y+y^2).toNat
      have nonneg : 0≤x^2+x*y+y^2 := by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg (x+y)]
      have keq : (k:ℤ)=x^2+x*y+y^2 := Int.toNat_of_nonneg nonneg
      have prod : m=p^2*k := by
        rw [hx,hy] at eq
        exact_mod_cast (show (m:ℤ)=(p:ℤ)^2*(k:ℤ) by rw [keq]; linear_combination eq)
      have kpos : 0<k := by
        by_contra! hh
        have zk : k=0 := by omega
        simp [zk] at prod
        omega
      have pbig : 1<p^2 := by have := hp.two_le; nlinarith
      have less : k < m := by rw [prod]; simpa using Nat.mul_lt_mul_of_pos_right pbig kpos
      obtain ⟨j,hj⟩ := ih k less kpos x y keq
      rw [prod,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) kpos.ne',
        hp.factorization_pow,Finsupp.add_apply,Finsupp.single_eq_same,hj]
      exact ⟨j+1,by omega⟩
    · simp [Nat.factorization_eq_zero_of_not_dvd d]

theorem norm_mul {m n : ℕ}
    (hm : ∃ a b : ℤ, (m:ℤ)=a^2+3*b^2) (hn : ∃ c d : ℤ, (n:ℤ)=c^2+3*d^2) :
    ∃ u v : ℤ, ((m*n:ℕ):ℤ)=u^2+3*v^2 := by
  obtain ⟨a,b,ha⟩ := hm
  obtain ⟨c,d,hc⟩ := hn
  exact ⟨a*c-3*b*d,a*d+b*c,by rw [Nat.cast_mul,ha,hc]; ring⟩

theorem norm_pow {p : ℕ} (repr : ∃ u v : ℤ, (p:ℤ)=u^2+3*v^2) (e : ℕ) :
    ∃ u v : ℤ, ((p^e:ℕ):ℤ)=u^2+3*v^2 := by
  induction e with
  | zero => exact ⟨1,0,by norm_num⟩
  | succ e ih => rw [pow_succ]; exact norm_mul ih repr

theorem of_even_valuations {m : ℕ} (hm : 0 < m)
    (even : ∀ q : ℕ, q.Prime → q%3=2 → Even (m.factorization q)) :
    ∃ u v : ℤ, (m:ℤ)=u^2+3*v^2 := by
  have powers (p : ℕ) (hp : p.Prime) : ∃ u v : ℤ,
      ((p^(m.factorization p):ℕ):ℤ)=u^2+3*v^2 := by
    by_cases split : p%3=1
    · exact norm_pow (split_prime hp split) _
    by_cases bad : p%3=2
    · obtain ⟨j,hj⟩ := even p hp bad
      exact ⟨(p:ℤ)^j,0,by rw [hj,pow_add]; push_cast; ring⟩
    have dvd : 3 ∣ p := by omega
    have ep := (Nat.dvd_prime hp).mp dvd
    have eqp : p=3 := by omega
    subst p
    exact norm_pow ⟨0,1,by norm_num⟩ _
  have product (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime) : ∃ u v : ℤ,
      ((∏ p ∈ T, p^(m.factorization p) : ℕ):ℤ)=u^2+3*v^2 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1,0,by simp⟩
    | @insert q T fresh ih =>
      rw [Finset.prod_insert fresh]
      exact norm_mul (powers _ (pr _ (Finset.mem_insert_self ..)))
        (ih (fun p hp => pr _ (Finset.mem_insert_of_mem hp)))
  have eq : ∏ p ∈ m.primeFactors, p^(m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
  rw [←eq]
  exact product _ (fun _ h => Nat.prime_of_mem_primeFactors h)

end OMA.R_oeis_a338696_R1_H1_R2

open OMA.R_oeis_a338696_R1_H1_R2

theorem OMA.solution : OMA.R_oeis_a338696_R1_H1_R2.H2 := by
  intro m hm
  constructor
  · rintro ⟨u,v,eq⟩ p hp h
    apply norm_even_valuation m hp h hm (u-v) (2*v)
    linear_combination eq
  · exact of_even_valuations hm
