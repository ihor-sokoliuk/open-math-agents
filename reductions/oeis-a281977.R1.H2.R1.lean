import OMAReductions.R_oeis_a281977_R1

/-!
# An interval and one square test for the constrained four-square problem

Write x=a². A sign of the second square root is a+4j, so h=-y+z+2w
equals a²+aj+2j². The inverse parity conditions are automatic. When
S=n−a⁴, the nonnegative sector is the single interval
|5w−2h| ≤ sqrt(5S−h²), with w≥0. Within it one explicit square test
recovers y,z. Both outer variables have bounds of fourth-root size.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a281977_R1_H2_R1
open scoped Classical

/-- All variables lie in explicit finite ranges, with no sign choices or
residue constraints required in the remaining square test. -/
def H1 : Prop := ∀ n : ℕ, 300 < n →
    (¬ ∃ c : ℕ, ∃ k : ℤ, (n : ℤ)=625*(c : ℤ)^4+125*((c : ℤ)^2+c*k+2*k^2)^2) → ∃ a : ℕ, ∃ j w : ℤ,
    let A : ℤ := a
    let S := (n : ℤ)-A^4
    let h := A^2+A*j+2*j^2
    let D := Int.sqrt (5*S-h^2)
    let T := 2*(S-w^2)-(h-2*w)^2
    369*A^4 ≤ 320*n ∧ 49*j^4 ≤ 80*n ∧ 0 < 5*S-h^2 ∧
    (13 ∣ 6*S-h^2 → 169 ∣ 6*S-h^2) ∧
    max 0 ((2*h-D+4)/5) ≤ w ∧ w ≤ (2*h+D)/5 ∧ (Int.sqrt T)^2=T

/-- Unconditional inverse on the closed nonnegative sector, including
w=0, y=0, z=0 and the double root. -/
def H2 : Prop := ∀ S h w : ℤ, 0 ≤ w → (5*w-2*h)^2 ≤ 5*S-h^2 →
    IsSquare (2*(S-w^2)-(h-2*w)^2) →
    ∃ y z : ℕ, (y : ℤ)^2+(z : ℤ)^2+w^2=S ∧ -(y : ℤ)+z+2*w=h

/-- Root signs absorb the complete mod-eight restriction. -/
theorem root_parameter {a r h : ℤ} (hs : r^2+7*a^2=8*h) :
    ∃ j : ℤ, h=a^2+a*j+2*j^2 ∧ (a+4*j)^2=r^2 := by
  have table (u v : ℤ) (hu : 0≤u) (hu' : u<8) (hv : 0≤v) (hv' : v<8)
      (e : u^2%8=v^2%8) : u%4=v%4 ∨ (u+v)%4=0 := by
    interval_cases u <;> interval_cases v <;> revert e <;> decide
  have e : (r%8)^2%8=(a%8)^2%8 := by
    simp only [pow_two,← Int.mul_emod]
    simp only [pow_two] at hs
    omega
  have cls := table (r%8) (a%8) (by omega) (by omega) (by omega) (by omega) e
  rcases cls with same | opp
  · let j := (r-a)/4
    have eq : a+4*j=r := by dsimp [j]; omega
    refine ⟨j,?_,by rw [eq]⟩
    rw [←eq] at hs
    nlinarith
  · let j := (-r-a)/4
    have eq : a+4*j= -r := by dsimp [j]; omega
    refine ⟨j,?_,by rw [eq]; ring⟩
    have rr : r= -(a+4*j) := by omega
    rw [rr] at hs
    nlinarith

theorem sector_interval {S h w : ℤ} :
    (0 ≤ w ∧ (5*w-2*h)^2 ≤ 5*S-h^2) ↔
    (0 ≤ 5*S-h^2 ∧ max 0 ((2*h-Int.sqrt (5*S-h^2)+4)/5) ≤ w ∧
      w ≤ (2*h+Int.sqrt (5*S-h^2))/5) := by
  let V := 5*S-h^2
  let D := Int.sqrt V
  have abs_bound (hv : 0 ≤ V) (u : ℤ) : u^2 ≤ V ↔ -D ≤ u ∧ u ≤ D := by
    have l : D^2 ≤ V := by
      have h := Nat.sqrt_le' V.toNat
      zify [hv] at h
      rw [Int.toNat_of_nonneg hv] at h
      exact h
    have r : V < (D+1)^2 := by
      have h := Nat.lt_succ_sqrt' V.toNat
      zify [hv] at h
      rw [Int.toNat_of_nonneg hv] at h
      exact h
    have dp : 0 ≤ D := Int.sqrt_nonneg _
    constructor
    · intro sq
      constructor
      · by_contra! bad
        have a : D+1 ≤ -u := by omega
        have b := (sq_le_sq₀ (by omega : 0 ≤ D+1) (by omega : 0 ≤ -u)).mpr a
        nlinarith
      · by_contra! bad
        have a : D+1 ≤ u := by omega
        have b := (sq_le_sq₀ (by omega : 0 ≤ D+1) (by omega : 0 ≤ u)).mpr a
        nlinarith
    · rintro ⟨a,b⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr b) (by omega : 0 ≤ D+u)]
  change (0 ≤ w ∧ _ ≤ V) ↔ (0 ≤ V ∧ max 0 ((2*h-D+4)/5) ≤ w ∧ w ≤ (2*h+D)/5)
  constructor
  · rintro ⟨hw,b⟩
    have hv : 0 ≤ V := (sq_nonneg _).trans b
    obtain ⟨l,r⟩ := (abs_bound hv _).mp b
    exact ⟨hv,max_le hw (by omega),by omega⟩
  · rintro ⟨hv,b,r⟩
    obtain ⟨hw,l⟩ := max_le_iff.mp b
    exact ⟨hw,(abs_bound hv _).mpr ⟨by omega,by omega⟩⟩

theorem parameter_bounds {a j S h n : ℤ} (hs : S=n-a^4) (hh : h=a^2+a*j+2*j^2)
    (hv : h^2 ≤ 5*S) : 369*a^4 ≤ 320*n ∧ 49*j^4 ≤ 80*n := by
  have e : 7*a^2 ≤ 8*h := by nlinarith [sq_nonneg (a+4*j)]
  have f : 7*j^2 ≤ 4*h := by nlinarith [sq_nonneg (2*a+j)]
  have hp : 0 ≤ h := by nlinarith [sq_nonneg a]
  have ea := (sq_le_sq₀ (by positivity : 0 ≤ 7*a^2) (by positivity : 0 ≤ 8*h)).mpr e
  have fj := (sq_le_sq₀ (by positivity : 0 ≤ 7*j^2) (by positivity : 0 ≤ 4*h)).mpr f
  constructor <;> nlinarith [sq_nonneg (a^2)]

/-- A local sieve for the binary form. If 13 divides the right-hand side,
both coordinates vanish modulo 13, so its square divides it as well. -/
theorem obstruction13 (u t : ℤ) (dv : 13 ∣ 2*u^2+3*t^2) : 169 ∣ 2*u^2+3*t^2 := by
  have null : ∀ a b : ZMod 13, 2*a^2+3*b^2=0 → a=0 ∧ b=0 := by decide
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*u^2+3*t^2) 13).mpr dv
  push_cast at z
  obtain ⟨a,b⟩ := null _ _ z
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u 13).mp a
  obtain ⟨l,hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t 13).mp b
  refine ⟨2*k^2+3*l^2,?_⟩
  rw [hk,hl]; ring

/-- At the endpoint 5S=h², the anisotropic form a²+aj+2j² over F₅
forces both parameters to be multiples of five. -/
theorem boundary_form {a : ℕ} {j n : ℤ}
    (e : 5*(n-(a : ℤ)^4)=((a : ℤ)^2+a*j+2*j^2)^2) :
    ∃ c : ℕ, ∃ k : ℤ, n=625*(c : ℤ)^4+125*((c : ℤ)^2+c*k+2*k^2)^2 := by
  let h := (a : ℤ)^2+a*j+2*j^2
  have dv : 5∣h^2 := ⟨n-(a : ℤ)^4,e.symm⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (h^2) 5).mpr dv
  push_cast at hz
  have nil : ∀ x : ZMod 5, x^2=0 → x=0 := by decide
  have zero : (h : ZMod 5)=0 := nil _ hz
  have table : ∀ x y : ZMod 5, x^2+x*y+2*y^2=0 → x=0 ∧ y=0 := by decide
  dsimp [h] at zero
  push_cast at zero
  obtain ⟨ca,ck⟩ := table _ _ zero
  obtain ⟨c,hc⟩ := (ZMod.natCast_eq_zero_iff a 5).mp ca
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd j 5).mp ck
  refine ⟨c,k,?_⟩
  rw [hc,hk] at e
  push_cast at e
  nlinarith only [e]

/-- Every member of the resulting infinite boundary family has an explicit
nonnegative representation, with y=0 and w=2z. -/
theorem boundary_family {n c : ℕ} {k : ℤ}
    (e : (n : ℤ)=625*(c : ℤ)^4+125*((c : ℤ)^2+c*k+2*k^2)^2) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ IsSquare x ∧
      IsSquare (-7*(x : ℤ)-8*(y : ℤ)+8*(z : ℤ)+16*(w : ℤ)) := by
  let H := (c : ℤ)^2+c*k+2*k^2
  have hp : 0 ≤ 5*H := by dsimp [H]; nlinarith [sq_nonneg ((c : ℤ)+4*k),sq_nonneg (c : ℤ)]
  refine ⟨(5*c)^2,0,(5*H).toNat,2*(5*H).toNat,?_,⟨5*c,by ring⟩,
    5*(c : ℤ)+20*k,?_⟩
  · zify
    rw [Int.toNat_of_nonneg hp]
    dsimp [H]; nlinarith only [e]
  · push_cast
    rw [Int.toNat_of_nonneg hp]
    dsimp [H]; ring


/-- Every original witness passes the search conditions, including the
outer bounds and the mod-169 sieve. Thus the new search is exact. -/
theorem search_of_target (target : OMA.R_oeis_a281977_R1.H2) : H1 := by
  intro n hn off
  obtain ⟨x,y,z,w,norm,⟨a,ea⟩,⟨r,er⟩⟩ := target n hn
  let A : ℤ := a
  let Y : ℤ := y
  let Z : ℤ := z
  let W : ℤ := w
  let S := (n : ℤ)-A^4
  let h := -Y+Z+2*W
  have SS : Y^2+Z^2+W^2=S := by
    dsimp [Y,Z,W,S,A]
    rw [ea] at norm
    zify at norm
    nlinarith
  have transformed : r^2+7*A^2=8*h := by
    dsimp [A,h,Y,Z,W]
    rw [ea] at er
    push_cast at er
    nlinarith
  obtain ⟨j,hj,_⟩ := root_parameter transformed
  have cone : (5*W-2*h)^2 ≤ 5*S-h^2 := by
    rw [←SS]; dsimp [h]
    nlinarith [mul_nonneg (by positivity : 0≤Y) (by positivity : 0≤Z)]
  obtain ⟨hv,lo,hi⟩ := (sector_interval (w := W)).mp ⟨by dsimp [W]; positivity,cone⟩
  have bounds := parameter_bounds (a := A) (n := (n : ℤ)) rfl hj (by omega)
  have binary : 6*S-h^2=2*(Y-Z+W)^2+3*(Y+Z)^2 := by rw [←SS]; dsimp [h]; ring
  have sieve : 13∣6*S-h^2 → 169∣6*S-h^2 := by
    rw [binary]; exact obstruction13 _ _
  have tested : (Int.sqrt (2*(S-W^2)-(h-2*W)^2))^2=2*(S-W^2)-(h-2*W)^2 := by
    rw [pow_two (Int.sqrt _)]
    apply (Int.exists_mul_self _).mp
    refine ⟨Y+Z,?_⟩
    rw [←SS]; dsimp [h]; ring
  have strict : 0 < 5*S-h^2 := by
    by_contra! bad
    exact off (boundary_form (a := a) (j := j) (by dsimp [S,A] at *; rw [←hj]; omega))
  refine ⟨a,j,W,?_⟩
  change 369*A^4 ≤ _ ∧ 49*j^4 ≤ _ ∧ 0 < 5*S-(A^2+A*j+2*j^2)^2 ∧ _
  rw [←hj]
  exact ⟨bounds.1,bounds.2,strict,sieve,lo,hi,tested⟩


theorem main : H1 → H2 → OMA.R_oeis_a281977_R1.H2 := by
  intro search inverse n hn
  by_cases edge : ∃ c : ℕ, ∃ k : ℤ, (n : ℤ)=625*(c : ℤ)^4+125*((c : ℤ)^2+c*k+2*k^2)^2
  · obtain ⟨c,k,eq⟩ := edge
    exact boundary_family eq
  obtain ⟨a,j,w,data⟩ := search n hn edge
  dsimp only at data
  obtain ⟨_,_,hv,_,lo,hi,eq⟩ := data
  let A : ℤ := a
  let S := (n : ℤ)-A^4
  let h := A^2+A*j+2*j^2
  let T := 2*(S-w^2)-(h-2*w)^2
  have cone := (sector_interval (S := S) (h := h) (w := w)).mpr ⟨hv.le,lo,hi⟩
  change (Int.sqrt T)^2=T at eq
  have sq : IsSquare T := ⟨Int.sqrt T,by rw [←pow_two]; exact eq.symm⟩
  obtain ⟨y,z,rep,lin⟩ := inverse S h w cone.1 cone.2 sq
  refine ⟨a^2,y,z,w.toNat,?_,⟨a,by ring⟩,a+4*j,?_⟩
  · zify
    rw [Int.toNat_of_nonneg cone.1]
    dsimp [S,A] at rep
    nlinarith
  · push_cast
    rw [Int.toNat_of_nonneg cone.1]
    dsimp [h,A] at lin
    nlinarith

end OMA.R_oeis_a281977_R1_H2_R1
