import OMAReductions.R_oeis_a338696_R1

/-!
# A prime-factor condition for the cubic shift

The completed square is the one in the merged sibling reduction R1. The
criterion below eliminates both coordinates of the remaining binary form.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a338696_R1_H1_R2

open OMA.S_oeis_a338696

/-- Find one cube shift whose residual has even multiplicity at every
prime congruent to two modulo three. -/
def H1 : Prop := ∀ n : ℕ, 60<n → Even n → ∃ x : ℕ, x^3≤n ∧
  ∀ p : ℕ, p.Prime → p%3=2 → Even ((3*(n-x^3)+1).factorization p)

/-- Prime-factor characterization of the positive values of the diagonal norm. -/
def H2 : Prop := ∀ m : ℕ, 0 < m →
  ((∃ u v : ℤ, (m:ℤ)=u^2+3*v^2) ↔
    ∀ p : ℕ, p.Prime → p%3=2 → Even (m.factorization p))

/-- Enter the signed triple in the finite counting box from the statement. -/
theorem counted {n x y : ℕ} {z : ℤ}
    (eq : (x:ℤ)^3+(y:ℤ)^2+z*(3*z+2)=n) : 0<a n := by
  have step : 0≤z*(z+1) := by
    rcases le_or_gt 0 z with h|h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have zz : z^2≤z*(3*z+2) := by nlinarith
  have xx : (x:ℤ)^2≤(x:ℤ)^3 := by
    by_cases h : x=0
    · simp [h]
    · have big : (1:ℤ)≤x := by omega
      nlinarith [mul_nonneg (sq_nonneg (x:ℤ)) (sub_nonneg.mpr big)]
  have sx : x≤n.sqrt := Nat.le_sqrt'.mpr (by exact_mod_cast (show (x:ℤ)^2≤n by nlinarith [sq_nonneg z,sq_nonneg (y:ℤ)]))
  have sy : y≤n.sqrt := Nat.le_sqrt'.mpr (by exact_mod_cast (show (y:ℤ)^2≤n by nlinarith [sq_nonneg z,sq_nonneg (x:ℤ)]))
  have abs_sq : (z.natAbs:ℤ)^2=z^2 := by rw [Int.natCast_natAbs]; exact sq_abs z
  have sz : z.natAbs≤n.sqrt := Nat.le_sqrt'.mpr (by exact_mod_cast (show (z.natAbs:ℤ)^2≤n by nlinarith [sq_nonneg (x:ℤ),sq_nonneg (y:ℤ)]))
  have bz : -(n.sqrt:ℤ)≤z ∧ z≤n.sqrt := by
    have h : |z| ≤ (n.sqrt:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast sz
    exact abs_le.mp h
  apply Finset.card_pos.mpr
  refine ⟨(x,y,z),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show y<n.sqrt+1 by omega),?_⟩⟩,eq⟩⟩
  exact Finset.mem_image.mpr ⟨(z+n.sqrt).toNat,Finset.mem_range.mpr (by omega),show (↑(z+↑n.sqrt).toNat:ℤ)-↑n.sqrt=z by omega⟩

/-- Pick the sign of u that is 1 modulo 3 and recover an unrestricted
integer z. Taking the absolute value of v supplies the nonnegative y. -/
theorem lift_norm {n x : ℕ} (hx : x^3≤n) {u v : ℤ}
    (eq : ((3*(n-x^3)+1:ℕ):ℤ)=u^2+3*v^2) : 0<a n := by
  push_cast [Nat.cast_sub hx] at eq
  have nz : u%3≠0 := by
    intro zero
    have hd : 3 ∣ u := by omega
    obtain ⟨c,hc⟩ := hd
    rw [hc] at eq
    have : 3*(n:ℤ)-3*(x:ℤ)^3+1=3*(3*c^2+v^2) := by linarith only [eq]
    omega
  have choose : ∃ s : ℤ, (s=u ∨ s= -u) ∧ s%3=1 := by
    by_cases h : u%3=1
    · exact ⟨u,Or.inl rfl,h⟩
    · exact ⟨-u,Or.inr rfl,by omega⟩
  obtain ⟨s,hs,modulus⟩ := choose
  have sq : s^2=u^2 := by rcases hs with rfl|rfl <;> ring
  let z := (s-1)/3
  have ez : s=3*z+1 := by dsimp [z]; omega
  have va : (v.natAbs:ℤ)^2=v^2 := by rw [Int.natCast_natAbs]; exact sq_abs v
  apply counted (x:=x) (y:=v.natAbs) (z:=z)
  rw [ez] at sq
  nlinarith only [eq,sq,va]

/-- For every n, the cube-factor test also follows from a counted triple.
In particular no witnesses are lost on passing to H1. -/
theorem positive_iff_shift (criterion : H2) (n : ℕ) : 0<a n ↔
    ∃ x : ℕ, x^3≤n ∧ ∀ p : ℕ, p.Prime → p%3=2 → Even ((3*(n-x^3)+1).factorization p) := by
  constructor
  · intro count
    obtain ⟨⟨x,y,z⟩,mem⟩ := Finset.card_pos.mp count
    have eq : (x:ℤ)^3+(y:ℤ)^2+z*(3*z+2)=n := (Finset.mem_filter.mp mem).2
    have zn : 0≤z*(z+1) := by
      rcases le_or_gt 0 z with h|h
      · exact mul_nonneg h (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hx : x^3≤n := by exact_mod_cast (show (x:ℤ)^3≤n by nlinarith [sq_nonneg z,sq_nonneg (y:ℤ)])
    refine ⟨x,hx,(criterion _ (by omega)).mp ⟨3*z+1,y,?_⟩⟩
    push_cast [Nat.cast_sub hx]
    linear_combination -3*eq
  · rintro ⟨x,hx,h⟩
    obtain ⟨u,v,eq⟩ := (criterion (3*(n-x^3)+1) (by omega)).mpr h
    exact lift_norm hx eq


theorem main : H1 → H2 → OMA.R_oeis_a338696_R1.H1 := by
  intro shift criterion n big even
  obtain ⟨x,hx,h⟩ := shift n big even
  obtain ⟨u,v,eq⟩ := (criterion (3*(n-x^3)+1) (by omega)).mpr h
  exact lift_norm hx eq

end OMA.R_oeis_a338696_R1_H1_R2
