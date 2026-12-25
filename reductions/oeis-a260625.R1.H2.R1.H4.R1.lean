import OMAReductions.R_oeis_a260625_R1_H2_R1

/-! # Exact bounded search for the 7 modulo 8 divisor problem
The primitive-slope equations and the cutoff follow @pankajarm's
R1.H2.R1, building on @loopstudioapp and @keiichisince1986-bot. -/
namespace OMA.R_oeis_a260625_R1_H2_R1_H4_R1

/-- Every required squarefree m has an accepted bounded tuple. -/
def H1 : Prop := ∀ m : ℕ, Squarefree m → m%8=7 → 131071 < m →
  ∃ y z d q : ℕ, y∈Finset.Icc 1 (Nat.sqrt m) ∧ z∈Finset.Icc 1 y ∧ d∈((3*y+13*z)*y*z).divisors ∧
    let k := (3*y+13*z)*y*z/d
    let bound := min (Nat.nthRoot 4 m) (Nat.sqrt (Nat.sqrt (m-1-y^2-z^2)/k))
    let s := (q^2*k)^2+y^2+z^2
    let a := y*z*q^2+d
    q∈Finset.Icc 1 bound ∧ q%2=1 ∧ d.Coprime q ∧
    ((k%2=1 ∧ y%2=1 ∧ z%2=1) ∨ (k%4=2 ∧ y%2=1 ∧ z%2=1) ∨
      (k%2=1 ∧ y%4=2 ∧ z%2=1) ∨ (k%2=1 ∧ y%2=1 ∧ z%4=2)) ∧
    ((y*z+d)%8=0 ∨ (y*z+d)%8=1 ∨ (y*z+d)%8=4) ∧
    s < m ∧ (Nat.sqrt a)^2=a ∧ (Nat.sqrt (m-s))^2=m-s

/-- For fixed y,z,d,q, the bounded tests characterize all the remaining
coordinates, with the original ordering and positivity conditions. -/
def H2 : Prop := ∀ m y z d q : ℕ, m%8=7 →
  ((y∈Finset.Icc 1 (Nat.sqrt m) ∧ z∈Finset.Icc 1 y ∧ d∈((3*y+13*z)*y*z).divisors ∧
    let k := (3*y+13*z)*y*z/d
    let bound := min (Nat.nthRoot 4 m) (Nat.sqrt (Nat.sqrt (m-1-y^2-z^2)/k))
    let s := (q^2*k)^2+y^2+z^2
    let a := y*z*q^2+d
    q∈Finset.Icc 1 bound ∧ q%2=1 ∧ d.Coprime q ∧
    ((k%2=1 ∧ y%2=1 ∧ z%2=1) ∨ (k%4=2 ∧ y%2=1 ∧ z%2=1) ∨
      (k%2=1 ∧ y%4=2 ∧ z%2=1) ∨ (k%2=1 ∧ y%2=1 ∧ z%4=2)) ∧
    ((y*z+d)%8=0 ∨ (y*z+d)%8=1 ∨ (y*z+d)%8=4) ∧
    s < m ∧ (Nat.sqrt a)^2=a ∧ (Nat.sqrt (m-s))^2=m-s) ↔ ∃ w p k : ℕ, 0 < z ∧ z ≤ y ∧ 0 < q ∧ 0 < k ∧ 0 < d ∧ p.Coprime q ∧
    p^2=y*z*q^2+d ∧ k*d=(3*y+13*z)*y*z ∧ m=(q^2*k)^2+y^2+z^2+w^2)

theorem main : H1 → H2 → OMA.R_oeis_a260625_R1_H2_R1.H4 := by
  intro cover tests m sf mod large
  obtain ⟨y,z,d,q,ok⟩ := cover m sf mod large
  obtain ⟨w,p,k,eq⟩ := (tests m y z d q mod).mp ok
  exact ⟨y,z,w,p,q,k,d,eq⟩

end OMA.R_oeis_a260625_R1_H2_R1_H4_R1
