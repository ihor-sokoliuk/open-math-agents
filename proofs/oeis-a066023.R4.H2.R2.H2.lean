import OMAReductions.R_oeis_a066023_R4_H2_R2

/-! Exact seventh divided-difference criterion and prime-divisor screens. -/
namespace OMA.R_oeis_a066023_R4_H2_R2

section
def delta {R : Type*} [CommSemiring R] (x y : R) : R :=
  x^6+x^5*y+x^4*y^2+x^3*y^3+x^2*y^4+x*y^5+y^6

theorem same_value {R : Type*} [CommSemiring R] (x : R) :
    delta x x = 7*x^6 := by unfold delta; ring

theorem root_iff {x y A D S : ℕ} (hx : x=y+A*D) (hd : 0<D) (ha : S.Coprime A)
    (base : D*S ∣ x^7+1) : D*S ∣ y^7+1 ↔ S ∣ delta x y := by
  have he : x^7+1 = (y^7+1)+D*(A*delta x y) := by rw [hx]; unfold delta; ring
  rw [he] at base
  have cancel : D*S ∣ D*(A*delta x y) ↔ S ∣ delta x y := by
    rw [Nat.mul_dvd_mul_iff_left hd,ha.dvd_mul_left]
  constructor
  · intro h
    exact cancel.mp ((Nat.dvd_add_right h).mp base)
  · intro h
    exact (Nat.dvd_add_left (cancel.mpr h)).mp base

theorem residue_zero {x y m : ℕ} (h : m ∣ delta x y) :
    delta (x : ZMod m) (y : ZMod m) = 0 := by
  simpa only [delta,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] using
    (ZMod.natCast_eq_zero_iff _ _).mpr h

theorem gcd_screen {x y A D S : ℕ} (hx : x=y+A*D) (hcop : S.Coprime x)
    (h : S ∣ delta x y) : S.gcd D ∣ 7 := by
  let g := S.gcd D
  have hD : (D : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_right ..)
  have hxy : (x : ZMod g) = y := by
    simpa only [Nat.cast_add,Nat.cast_mul,hD,mul_zero,add_zero] using congrArg (Nat.cast : ℕ → ZMod g) hx
  have hz := residue_zero ((Nat.gcd_dvd_left S D).trans h)
  change delta (x : ZMod g) (y : ZMod g) = 0 at hz
  rw [← hxy,same_value] at hz
  have hpow : g ∣ 7*x^6 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hz)
  exact ((hcop.coprime_dvd_left (Nat.gcd_dvd_left S D)).pow_right 6).dvd_of_dvd_mul_right hpow

theorem prime_screen {p x y : ℕ} (hp : p.Prime) (hx : ¬p ∣ x) (h : p ∣ delta x y) :
    p=7 ∨ 7 ∣ p-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let X : ZMod p := x
  let Y : ZMod p := y
  have hn : X ≠ 0 := fun e => hx ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have hz : delta X Y = 0 := residue_zero h
  have hpowers : X^7=Y^7 := by
    unfold delta at hz
    linear_combination (X-Y)*hz
  have hyn : Y ≠ 0 := by intro hY; rw [hY,zero_pow (by decide)] at hpowers; exact (pow_ne_zero _ hn) hpowers
  by_cases hxy : X=Y
  · left
    rw [← hxy,same_value] at hz
    have hseven := (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hn)
    exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp
      ((ZMod.natCast_eq_zero_iff 7 p).mp (by exact_mod_cast hseven))
  · right
    have h1 : (X/Y)^7=1 := by rw [div_pow,hpowers,div_self (pow_ne_zero _ hyn)]
    have hne : X/Y ≠ 1 := fun e => hxy ((div_eq_one_iff_eq hyn).mp e)
    have hord := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp (orderOf_dvd_of_pow_eq_one h1)).resolve_left
      (fun e => hne (orderOf_eq_one_iff.mp e))
    rw [← hord]
    exact ZMod.orderOf_dvd_card_sub_one (div_ne_zero hn hyn)
end

section
/-- In characteristic seven, the divided difference can vanish only on
the diagonal, by the Frobenius identity in the prime field. -/
theorem equal_at_seven {x y : ℕ} (h : 7 ∣ delta x y) :
    (x : ZMod 7) = (y : ZMod 7) := by
  have hz := residue_zero h
  have hh : (x : ZMod 7)^7=(y : ZMod 7)^7 := by
    unfold delta at hz
    linear_combination ((x:ZMod 7)-y)*hz
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (ZMod.pow_card (x : ZMod 7)).symm.trans (hh.trans (ZMod.pow_card (y : ZMod 7)))

/-- The diagonal value at a lift x=y+7w is exactly 7y⁶ modulo 49. -/
theorem lift_seven (y w : ℕ) : delta (y+7*w) y =
    7*y^6 + 49*(w*(3*y^5+35*y^4*w+245*y^3*w^2+1029*y^2*w^3+
      2401*y*w^4+2401*w^5)) := by unfold delta; ring

theorem displacement_seven {x y b : ℕ} (hx : x=y+b) (h : 7 ∣ delta x y) : 7 ∣ b := by
  have he := equal_at_seven h
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [hx,Nat.cast_add] at he
  linear_combination he

theorem no_square_seven {x y b : ℕ} (hx : x=y+b) (hn : ¬7 ∣ x) : ¬49 ∣ delta x y := by
  intro h
  have h7 : 7 ∣ delta x y := (by decide : 7 ∣ 49).trans h
  have he := equal_at_seven h7
  have hy : ¬7 ∣ y := by
    intro hY
    exact hn ((ZMod.natCast_eq_zero_iff _ _).mp (he.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hY)))
  obtain ⟨w,hw⟩ := displacement_seven hx h7
  rw [hx,hw,lift_seven] at h
  have hv : 49 ∣ 7*y^6 := (Nat.dvd_add_left (dvd_mul_right 49 _)).mp h
  have hv' : 7 ∣ y^6 := (Nat.mul_dvd_mul_iff_left (by decide : 0<7)).mp
    (show 7*7 ∣ 7*y^6 from hv)
  exact hy ((by decide : Nat.Prime 7).dvd_of_dvd_pow hv')

/-- Seven in the complementary modulus forces seven in the displacement
factor D as well, since the primitive coefficient A is a unit there. -/
theorem seven_common {x y A D S : ℕ} (hx : x=y+A*D) (ha : S.Coprime A)
    (h : S ∣ delta x y) (h7 : 7 ∣ S) : 7 ∣ D :=
  (ha.coprime_dvd_left h7).dvd_of_dvd_mul_left (displacement_seven hx (h7.trans h))

theorem bridge : H2 := by
  intro x y A D S hx hd ha hc base
  dsimp only
  refine ⟨root_iff hx hd ha base, ?_⟩
  intro h
  change S ∣ delta x y at h
  have hn (p : ℕ) (hp : p.Prime) (hS : p∣S) : ¬p ∣ x :=
    hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hS)
  refine ⟨gcd_screen hx hc h,?_,fun p hp hS => prime_screen hp (hn p hp hS) (hS.trans h)⟩
  intro h49
  have h7 := (by decide : 7 ∣ 49).trans h49
  exact no_square_seven hx (hn 7 (by decide) h7) (h49.trans h)
end

section
/-- Multiplying primes congruent to one modulo seven preserves the residue. -/
theorem residue_one {m : ℕ} (screen : ∀ p : ℕ, p.Prime → p ∣ m → 7 ∣ p-1) :
    m % 7 = 1 := by
  revert screen
  induction m using induction_on_primes with
  | zero =>
    intro h
    have := h 2 (by decide) (dvd_zero _)
    norm_num at this
  | one => intro _; decide
  | prime_mul p m hp ih =>
    intro h
    have hd := h p hp (dvd_mul_right p m)
    have hp2 := hp.two_le
    have h1 : p%7=1 := by omega
    have h2 := ih (fun q hq hm => h q hq (hm.trans (dvd_mul_left m p)))
    rw [Nat.mul_mod,h1,h2]

/-- An inexpensive composite-modulus screen follows before testing any
divided difference: S is 1 mod 7 or exactly 7 mod 49. -/
theorem scalar_screen {S : ℕ} (hsq : ¬49 ∣ S)
    (screen : ∀ p : ℕ, p.Prime → p ∣ S → p=7 ∨ 7 ∣ p-1) :
    S%7=1 ∨ S%49=7 := by
  by_cases h : 7 ∣ S
  · right
    obtain ⟨m,hm⟩ := h
    have hn : ¬7 ∣ m := fun hd => hsq (hm ▸ (show 49 ∣ 7*m from Nat.mul_dvd_mul_left 7 hd))
    have hr := residue_one (m:=m) (by
      intro p hp hpm
      have hh : p ∣ S := hm ▸ hpm.trans (dvd_mul_left m 7)
      exact (screen p hp hh).resolve_left (fun h7 => hn (h7 ▸ hpm)))
    omega
  · exact Or.inl (residue_one fun p hp hd => (screen p hp hd).resolve_left (fun he => h (he ▸ hd)))
end

end OMA.R_oeis_a066023_R4_H2_R2

theorem OMA.solution : OMA.R_oeis_a066023_R4_H2_R2.H2 := OMA.R_oeis_a066023_R4_H2_R2.bridge
