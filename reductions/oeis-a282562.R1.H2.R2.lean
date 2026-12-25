import OMAReductions.R_oeis_a282562_R1

/-! # Square multiples of the primitive norms for A282562

The first square is taken in the integers, as in @keiichisince1986-bot's
statement, and the range is @dogaozden's R1.H2. -/
namespace OMA.R_oeis_a282562_R1_H2_R2

/-- Cover each n by a first-coordinate pair and a square multiple of a
primitive norm from a reduced slope. -/
def H1 : Prop := ∀ n : ℕ, 300 < n → ∃ x y m k t : ℕ,
  IsSquare (2*x-y : ℤ) ∧ 0 < k ∧ m.Coprime k ∧ 3*k ≤ m ∧ m ≤ 333*k ∧
  let A := 2*k*(333*k-m)
  let B := m^2-9*k^2
  let g := A.gcd B
  g ∣ 110880 ∧ n=x^2+y^2+t^2*((A/g)^2+(B/g)^2)

/-- The conic, including both axes and the origin, is exactly the union
of the indicated integral rays. Their normalization has bounded divisor. -/
def H2 : Prop := ∀ z w : ℕ, IsSquare (9*z^2+666*z*w+w^2) ↔
  ∃ m k t : ℕ, 0 < k ∧ m.Coprime k ∧ 3*k ≤ m ∧ m ≤ 333*k ∧
    let A := 2*k*(333*k-m)
    let B := m^2-9*k^2
    let g := A.gcd B
    g ∣ 110880 ∧ z=t*(A/g) ∧ w=t*(B/g)

theorem main : H1 → H2 → OMA.R_oeis_a282562_R1.H2 := by
  intro cover conic n hn
  obtain ⟨x,y,m,k,t,first,hk,hc,lo,hi,bound,eq⟩ := cover n hn
  let A := 2*k*(333*k-m)
  let B := m^2-9*k^2
  let g := A.gcd B
  refine ⟨x,y,t*(A/g),t*(B/g),?_,first,(conic _ _).mpr ⟨m,k,t,hk,hc,lo,hi,bound,rfl,rfl⟩⟩
  change n=x^2+y^2+t^2*((A/g)^2+(B/g)^2) at eq
  rw [eq]; ring

end OMA.R_oeis_a282562_R1_H2_R2
