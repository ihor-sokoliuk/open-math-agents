import OMAReductions.R_oeis_a349942_R2_H2_R1

/-! # Diagonal two-square representations and the surviving quartic fiber

The parent primitive and signed forms are due to @StarrySky123123. The two-square
prime representation theorem and the obstruction to −1 being a square are from mathlib.
-/
namespace A349942Diagonal

private theorem even_coordinates (x y : ℕ) (dv : 4 ∣ x^2+y^2) : 2 ∣ x ∧ 2 ∣ y := by
  have check : ∀ a b : Fin 4, (a.val^2+b.val^2)%4=0 →
      a.val%2=0 ∧ b.val%2=0 := by decide
  have ex : x%4 ≡ x [MOD 4] := by simp [Nat.ModEq]
  have ey : y%4 ≡ y [MOD 4] := by simp [Nat.ModEq]
  have z := ((ex.pow 2).add (ey.pow 2)).trans (Nat.modEq_zero_iff_dvd.mpr dv)
  have both := check ⟨x%4,by omega⟩ ⟨y%4,by omega⟩ z
  dsimp only at both
  omega

private theorem inert_coordinates {p : ℕ} (hp : p.Prime) (three : p%4=3)
    (x y c : ℕ) (e : x^2+y^2=2*(p*c)^2) : p ∣ x ∧ p ∣ y := by
  letI : Fact p.Prime := ⟨hp⟩
  have modp := congrArg (fun n : ℕ => (n : ZMod p)) e
  have eq : (x:ZMod p)^2+(y:ZMod p)^2=0 := by simpa using modp
  have neg : (x:ZMod p)^2 = -(y:ZMod p)^2 := eq_neg_of_add_eq_zero_left eq
  constructor
  · rw [← ZMod.natCast_eq_zero_iff]
    by_contra ne
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq ne neg three
  · rw [← ZMod.natCast_eq_zero_iff]
    by_contra ne
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' ne neg three

private theorem descend (b : ℕ) :
    (∀ p : ℕ, p.Prime → p ∣ b → p%4 ≠ 1) →
    ∀ x y : ℕ, x^2+y^2=2*b^2 → x=y := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro blocked x y eq
    by_cases low : b ≤ 1
    · have lx := Nat.le_pow (a:=x) (by decide : 0<2)
      have ly := Nat.le_pow (a:=y) (by decide : 0<2)
      have cap : b^2 ≤ 1 := by interval_cases b <;> decide
      have h₁ : x < 3 := by omega
      have h₂ : y < 3 := by omega
      have tab : ∀ a v : Fin 3, ∀ k : Fin 2, a.val^2+v.val^2=2*k.val^2 → a.val=v.val := by decide
      exact tab ⟨x,h₁⟩ ⟨y,h₂⟩ ⟨b,by omega⟩ eq
    let p := b.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have dp : p ∣ b := Nat.minFac_dvd b
    obtain ⟨c,bc⟩ := dp
    have cp : 0<c := by by_contra! z; simp [show c=0 by omega] at bc;omega
    have lt : c<b := by
      have := Nat.mul_le_mul_right c hp.two_le
      omega
    have hs : p%4 ≠ 1 := blocked p hp ⟨c,bc⟩
    have dvd : p ∣ x ∧ p ∣ y := by
      rcases hp.eq_two_or_odd with two|odd
      · rw [two]
        apply even_coordinates
        refine ⟨2*c^2,?_⟩
        rw [bc,two] at eq
        nlinarith
      · apply inert_coordinates hp (by omega) x y c
        rwa [← bc]
    obtain ⟨⟨u,xu⟩,⟨v,yv⟩⟩ := dvd
    have e : p^2*(u^2+v^2)=p^2*(2*c^2) := by
      rw [xu,yv,bc] at eq
      nlinarith only [eq]
    have small := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) e
    have forbidden (q : ℕ) (hq : q.Prime) (qd : q ∣ c) : q%4 ≠ 1 :=
      blocked q hq (qd.trans ⟨p,by rw [bc,Nat.mul_comm p c]⟩)
    rw [xu,yv,ih c lt forbidden u v small]

private theorem split_obstruction (b : ℕ) (nonzero : b ≠ 0)
    (diag : ∀ x y : ℕ, x^2+y^2=2*b^2 → x=y)
    (p : ℕ) (hp : p.Prime) (dv : p ∣ b) : p%4 ≠ 1 := by
  intro mod1
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,hp2⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  have nzU : u ≠ 0 := by
    intro hz
    simp [hz] at hp2
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (hp2.symm ▸ hp)
  have nzV : v ≠ 0 := by
    intro hz
    simp [hz] at hp2
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (hp2.symm ▸ hp)
  let A : ℤ := (u:ℤ)^2-(v:ℤ)^2
  let B : ℤ := 2*(u:ℤ)*v
  have nzA : A ≠ 0 := by
    intro zero
    have same : (u:ℤ)^2=(v:ℤ)^2 := sub_eq_zero.mp zero
    have sameN : u^2=v^2 := by exact_mod_cast same
    omega
  have nzB : B ≠ 0 := by dsimp [B]; positivity
  have zrep : (u:ℤ)^2+(v:ℤ)^2=p := by exact_mod_cast hp2
  have ident : (((A+B).natAbs : ℕ):ℤ)^2 + (((A-B).natAbs : ℕ):ℤ)^2 = 2*(p:ℤ)^2 := by
    simp only [Int.natCast_natAbs,sq_abs]
    rw [← zrep]
    dsimp [A,B]; ring
  have repr : (A+B).natAbs^2+(A-B).natAbs^2=2*p^2 := by exact_mod_cast ident
  obtain ⟨c,bc⟩ := dv
  have cp : 0<c := by by_contra! le; simp [show c=0 by omega] at bc; contradiction
  have equal := diag ((A+B).natAbs*c) ((A-B).natAbs*c) (by
    rw [bc]; nlinarith only [congrArg (fun k : ℕ => k*c^2) repr])
  have absEq := Nat.eq_of_mul_eq_mul_right cp equal
  have squares := Int.natAbs_eq_iff_sq_eq.mp absEq
  exact (mul_ne_zero nzA nzB) (by nlinarith only [squares])

theorem diagonal : OMA.R_oeis_a349942_R2_H2_R1.H2 := by
  intro b
  constructor
  · intro diag
    by_cases z : b=0
    · exact Or.inl z
    · exact Or.inr (split_obstruction b z diag)
  · rintro (rfl|h)
    · intro u v e
      simp at e
      omega
    · exact descend b h

/-- The new arithmetic conditions on all fibers give exactly the original unique
diagonal situation. Thus they preserve the residual signed-witness problem. -/
theorem recover (parent : OMA.R_oeis_a349942_R2.H2) : OMA.R_oeis_a349942_R2_H2_R1.H1 := by
  intro n x y b cutoff prim eq primeCondition elsewhere
  have one (X Y u v : ℕ) (h : X^4+25*Y^4+u^2+v^2=n) : (X,Y)=(x,y) := by
    by_contra bad
    obtain ⟨q,hq,q3,odd⟩ := elsewhere X Y (by omega) bad
    have rep : ∃ u v : ℕ, n-(X^4+25*Y^4)=u^2+v^2 := ⟨u,v,by omega⟩
    exact odd (Nat.eq_sq_add_sq_iff.mp rep q hq q3)
  apply parent n cutoff prim
  · intro X Y u v h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (one X Y u v h)
    exact (diagonal b).mpr primeCondition u v (by omega)
  · refine ⟨(x,y,b),eq,?_⟩
    rintro ⟨X,Y,B⟩ e
    change X^4+25*Y^4+2*B^2=n at e
    have o := one X Y B B (by omega)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj o
    have sq : B^2=b^2 := by omega
    have be := Nat.pow_left_injective (by decide : 2 ≠ 0) sq
    subst B; rfl

end A349942Diagonal

theorem OMA.solution : OMA.R_oeis_a349942_R2_H2_R1.H2 := A349942Diagonal.diagonal
