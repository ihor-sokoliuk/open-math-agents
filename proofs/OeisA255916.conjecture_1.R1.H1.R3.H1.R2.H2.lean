import OMAReductions.R_OeisA255916_conjecture_1_R1_H1_R3_H1_R2

/-! The integral norm criterion and both directions of the shift reduction. -/
namespace OMA.R_OeisA255916_conjecture_1_R1_H1_R3_H1_R2

section
open OMA.R_OeisA255916_conjecture_1_R1_H1_R3

/-- Integral values of the norm on ℤ[√-2], restricted to natural norms. -/
def Norm (m : ℕ) := ∃ y z : ℤ, y^2+2*z^2=m

theorem norm_mul {m n : ℕ} (hm : Norm m) (hn : Norm n) : Norm (m*n) := by
  obtain ⟨a,b,h⟩ := hm
  obtain ⟨c,d,j⟩ := hn
  refine ⟨a*c-2*b*d,a*d+b*c,?_⟩
  push_cast
  rw [←h,←j]
  ring

theorem norm_one : Norm 1 := ⟨1,0,by norm_num⟩
theorem norm_two : Norm 2 := ⟨0,1,by norm_num⟩

theorem norm_pow {m : ℕ} (h : Norm m) (k : ℕ) : Norm (m^k) := by
  induction k with
  | zero => simpa using norm_one
  | succ k ih => simpa only [pow_succ] using norm_mul ih h

theorem norm_even_pow (m : ℕ) {k : ℕ} (hk : Even k) : Norm (m^k) := by
  obtain ⟨j,rfl⟩ := hk
  refine ⟨(m:ℤ)^j,0,?_⟩
  simp [pow_add,pow_two]

/-- The determinant-two binary descent is the parent’s two_norm theorem,
by @jmillertasirio. Its modular root hypothesis follows from reciprocity. -/
theorem norm_split_prime {p : ℕ} (hp : p.Prime) (h8 : p%8=1 ∨ p%8=3) : Norm p := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)).mpr h8
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective r
  have hroot : ((b^2+2 : ℤ) : ZMod p)=0 := by
    push_cast
    rw [sq,←hr]
    ring
  obtain ⟨y,z,h⟩ := Oct.Shift.Pairing.two_norm (d:=(p:ℤ)) (by exact_mod_cast hp.pos)
    ⟨b,(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hroot⟩
  exact ⟨y,z,h.symm⟩

theorem suffices_even : H2 := by
  intro m hm h
  have each (p : ℕ) (hp : p∈m.primeFactors) : Norm (p^m.factorization p) := by
    have pp := Nat.prime_of_mem_primeFactors hp
    by_cases he : p=2
    · subst p
      exact norm_pow norm_two _
    have odd := pp.mod_two_eq_one_iff_ne_two.mpr he
    by_cases hs : p%8=1 ∨ p%8=3
    · exact norm_pow (norm_split_prime pp hs) _
    exact norm_even_pow p (h p pp (by omega))
  change Norm m
  rw [Nat.prod_primeFactors_pow_factorization hm.ne']
  exact Finset.prod_induction _ Norm (fun _ _ ha hb => norm_mul ha hb) norm_one each
end

section
/-- An inert prime dividing a norm divides both coordinates. -/
theorem inert_coordinates {p : ℕ} (hp : p.Prime) (h8 : p%8=5 ∨ p%8=7)
    {y z : ℤ} (div : (p:ℤ) ∣ y^2+2*z^2) : (p:ℤ) ∣ y ∧ (p:ℤ) ∣ z := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr div
  push_cast at h
  have hz : (z : ZMod p)=0 := by
    by_contra nz
    have sqr : IsSquare (-2 : ZMod p) := by
      refine ⟨(y:ZMod p)/z,?_⟩
      field_simp [nz]
      linear_combination -h
    have alternate := (ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)).mp sqr
    omega
  have hy : (y : ZMod p)=0 := by simpa [hz] using h
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hy,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz⟩

theorem inert_even {p : ℕ} (hp : p.Prime) (h8 : p%8=5 ∨ p%8=7) (m : ℕ)
    (rep : Norm m) : Even (m.factorization p) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m=0
    · simp [hm]
    by_cases hd : p∣m
    · obtain ⟨y,z,r⟩ := rep
      have div : (p:ℤ)∣y^2+2*z^2 := by rw [r];exact_mod_cast hd
      obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := inert_coordinates hp h8 div
      let k := (u^2+2*v^2).toNat
      have hk : (k:ℤ)=u^2+2*v^2 := Int.toNat_of_nonneg (by positivity)
      have hkrep : Norm k := ⟨u,v,hk.symm⟩
      have msplit : m=p^2*k := by
        exact_mod_cast (show (m:ℤ)=(p:ℤ)^2*(k:ℤ) by rw [hk,←r];ring)
      have hp2 : 1 < p^2 := one_lt_pow₀ hp.one_lt (by decide)
      have kn : k≠0 := by intro e;simp [e,hm] at msplit
      have lt : k < m := by
        rw [msplit]
        simpa using Nat.mul_lt_mul_of_pos_right hp2 (Nat.pos_of_ne_zero kn)
      obtain ⟨t,ht⟩ := ih k lt hkrep
      rw [msplit,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) kn,
        Finsupp.add_apply,Nat.factorization_pow_self hp,ht]
      exact ⟨t+1,by omega⟩
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

theorem binary_iff (m : ℕ) : Norm m ↔
    ∀ p : ℕ, p.Prime → (p%8=5 ∨ p%8=7) → Even (m.factorization p) := by
  refine ⟨fun rep p hp h8 => inert_even hp h8 m rep,fun cond => ?_⟩
  by_cases h : m=0
  · subst m
    exact ⟨0,0,by norm_num⟩
  exact suffices_even m (Nat.pos_of_ne_zero h) cond
end

section
/-- The four roots of one modulo 35 give two signed classes. -/
theorem orient (x : ℤ) (h : x^2%35=1) :
    ∃ w : ℤ, w^2=x^2 ∧ (w%35=1 ∨ w%35=6) := by
  have table : ∀ k : Fin 35, k.val^2%35=1 →
      k.val=1 ∨ k.val=6 ∨ k.val=29 ∨ k.val=34 := by decide
  have range : 0 ≤ x%35 ∧ x%35 < 35 := by omega
  let k : Fin 35 := ⟨(x%35).toNat,by omega⟩
  have cast : (k.val : ℤ)=x%35 := Int.toNat_of_nonneg range.1
  have hh : (k.val:ℤ)^2%35=1 := by rw [cast,sq,←Int.mul_emod];simpa [sq] using h
  have kinds := table k (by exact_mod_cast hh)
  rcases kinds with eq|eq|eq|eq
  · exact ⟨x,rfl,Or.inl (by omega)⟩
  · exact ⟨x,rfl,Or.inr (by omega)⟩
  · exact ⟨-x,by ring,Or.inr (by omega)⟩
  · exact ⟨-x,by ring,Or.inl (by omega)⟩

/-- A squarefree integer above one cannot be an integer square. -/
theorem nonsquare {d : ℕ} (sf : Squarefree d) (large : 1<d) (x : ℤ) :
    x^2≠(d:ℤ) := by
  intro eq
  have hh := congrArg Int.natAbs eq
  have e : x.natAbs*x.natAbs=d := by simpa [sq,Int.natAbs_mul] using hh
  have unit := sf x.natAbs (by rw [e])
  have one : x.natAbs=1 := Nat.isUnit_iff.mp unit
  simp [one] at e
  omega

/-- In the squarefree case the first coordinate avoids zero modulo every
inert prime factor of d away from 35. -/
theorem inert_first_coordinate {p d : ℕ} (hp : p.Prime) (h8 : p%8=5 ∨ p%8=7)
    (sf : Squarefree d) (pd : p∣d) (away : ¬p∣35)
    {x y z : ℤ} (rep : x^2+35*y^2+70*z^2=d) : ¬(p:ℤ)∣x := by
  rintro ⟨a,rfl⟩
  have pdZ : (p:ℤ)∣d := by exact_mod_cast pd
  have h35 : ¬(p:ℤ)∣(35:ℤ) := by exact_mod_cast away
  have prime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hd : (p:ℤ)∣35*(y^2+2*z^2) := by
    obtain ⟨q,hq⟩ := pdZ
    exact ⟨q-p*a^2,by linear_combination rep+hq⟩
  obtain ⟨⟨b,rfl⟩,⟨c,rfl⟩⟩ := inert_coordinates hp h8 ((prime.dvd_mul.mp hd).resolve_left h35)
  have dd : (p:ℤ)*(p:ℤ)∣(d:ℤ) := ⟨a^2+35*b^2+70*c^2,by rw [←rep];ring⟩
  have one := Nat.isUnit_iff.mp (sf p (by exact_mod_cast dd))
  exact hp.ne_one one

theorem shifts_of_rep {d : ℕ} (hd : d%210=1) (large : 1<d) (sf : Squarefree d)
    (rep : ∃ x y z : ℤ, x^2+35*y^2+70*z^2=d) :
    ∃ w : ℤ, ∃ m : ℕ, (w%35=1 ∨ w%35=6) ∧ 0 < m ∧ (d:ℤ)=w^2+35*m ∧
      (∀ p : ℕ, p.Prime → (p%8=5 ∨ p%8=7) → Even (m.factorization p)) ∧
      ∀ p : ℕ, p.Prime → (p%8=5 ∨ p%8=7) → p∣d → ¬p∣35 → ¬(p:ℤ)∣w := by
  obtain ⟨x,y,z,h⟩ := rep
  let m := (y^2+2*z^2).toNat
  have hm : (m:ℤ)=y^2+2*z^2 := Int.toNat_of_nonneg (by positivity)
  have ds : (d:ℤ)=x^2+35*m := by rw [hm];linarith
  have pos : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro mz
    exact nonsquare sf large x (by simpa [mz] using ds.symm)
  have hm35 : d%35=1 := by
    rw [← Nat.mod_mod_of_dvd d (by decide : 35∣210),hd]
  have hz35 : (d:ℤ)%35=1 := by exact_mod_cast hm35
  have hx35 : (d:ℤ) ≡ x^2 [ZMOD 35] := Int.modEq_iff_dvd.mpr ⟨-(m:ℤ),by linarith⟩
  have r : x^2%35=1 := Eq.trans hx35.symm hz35
  obtain ⟨w,hw,hw'⟩ := orient x r
  refine ⟨w,m,hw',pos,by rwa [hw],(binary_iff m).mp ⟨y,z,hm.symm⟩,?_⟩
  intro p pp h8 pd away
  exact inert_first_coordinate (y:=y) (z:=z) pp h8 sf pd away (by rwa [hw])

theorem converse : OMA.R_OeisA255916_conjecture_1_R1_H1_R3.H1 → H1 := by
  intro rep d hmod hlarge hsf h23 hloc hthree htwo
  exact shifts_of_rep hmod (by omega) hsf (rep d hmod hlarge hsf h23 hloc hthree htwo)

theorem shift_iff : H1 ↔ OMA.R_OeisA255916_conjecture_1_R1_H1_R3.H1 :=
  ⟨fun h => main h suffices_even,converse⟩
end

end OMA.R_OeisA255916_conjecture_1_R1_H1_R3_H1_R2

theorem OMA.solution : OMA.R_OeisA255916_conjecture_1_R1_H1_R3_H1_R2.H2 := OMA.R_OeisA255916_conjecture_1_R1_H1_R3_H1_R2.suffices_even
