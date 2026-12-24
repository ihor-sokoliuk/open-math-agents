import OMAReductions.R_oeis_a349093_R1_H3_R1

/-!
# Fundamental Pell solutions through consecutive squarefree parts

Write the half-neighbors as a r² and b s². Their squarefree parts multiply to
the Pell coefficient and their roots multiply to half the y-coordinate.
Locally, a critical prime p must spend an integer slack j less than vₚ(m):
vₚ((m−1)!)+j=2vₚ(r)+[p∣a]. The right side has the corresponding test.
For vₚ(m)=1 this forces both the parity of the squarefree part and the
valuation of the root. The global simultaneous exclusion is open.

The conjecture is due to Lechoslaw Ratajczak. The critical prime criterion
comes from @perturbedmuffin (PR 133326), and the fundamental-solution branch
from @follperson. This reduction uses the exact floor, strict cutoff and
least positive Pell coordinate from that branch.
-/
namespace OMA.R_oeis_a349093_R1_H3_R1_H2_R1
open OMA.S_oeis_a349093

/-- Global exclusion for admissible squarefree factorizations with exact local slack. -/
def H1 : Prop := ∀ m a b r s : ℕ, 201 < m → 1<a*b → Squarefree (a*b) →
    a*b ∈ (P m).divisors → 0<r → 0<s → 1<b → a*r^2+1=b*s^2 →
    (a*r).Coprime (b*s) → IsSquare (-(a : ZMod b)) → IsSquare (b : ZMod a) →
    2*10^35<2*(a*r^2)+1 → (r*s)^2 ∣ P m / (a*b) →
    (∀ x y : ℕ, 1<x → x^2=1+(a*b)*y^2 → 2*(a*r^2)+1≤x) →
    ∀ p q : ℕ, p.Prime → q.Prime → p≠q → p∣m → q∣m →
      (∃ j < m.factorization p, (m-1).factorial.factorization p+j =
          2*r.factorization p + (if p∣a then 1 else 0)) →
      ¬∃ k < m.factorization q, (m-1).factorial.factorization q+k =
          2*s.factorization q + (if q∣b then 1 else 0)

/-- A uniform classification of consecutive factors of D times a square. -/
def H2 : Prop := ∀ m A D t : ℕ, 0 < m → 0<A → 1<D → Squarefree D →
    A*(A+1)=D*t^2 → A*(A+1) ∣ P m →
    ∃ a b r s : ℕ, D=a*b ∧ A=a*r^2 ∧ A+1=b*s^2 ∧ t=r*s ∧
    0<r ∧ 0<s ∧ (a*r).Coprime (b*s) ∧ IsSquare (-(a : ZMod b)) ∧
    IsSquare (b : ZMod a) ∧ ∀ p : ℕ, p.Prime → p∣m →
    (p^(m-1).factorial.factorization p ∣ A ↔ ∃ j < m.factorization p,
       (m-1).factorial.factorization p+j = 2*r.factorization p+(if p∣a then 1 else 0)) ∧
    (p^(m-1).factorial.factorization p ∣ A+1 ↔ ∃ j < m.factorization p,
       (m-1).factorial.factorization p+j = 2*s.factorization p+(if p∣b then 1 else 0))

theorem pell_neighbors {D : ℕ} {u : Pell.Solution₁ (D:ℤ)} (hu : Pell.IsFundamental u)
    (hx : Odd u.x.toNat) (hy : Even u.y.toNat) :
    ∃ A t : ℕ, u.x.toNat=2*A+1 ∧ u.y.toNat=2*t ∧ A*(A+1)=D*t^2 := by
  obtain ⟨A,hA⟩ := hx
  obtain ⟨t,ht⟩ := hy
  have hy' : u.y.toNat=2*t := by omega
  refine ⟨A,t,hA,hy',?_⟩
  have xint : u.x=(2*(A:ℤ)+1) := by
    rw [← Int.toNat_of_nonneg hu.x_pos.le]
    exact_mod_cast hA
  have yint : u.y=2*(t:ℤ) := by
    rw [← Int.toNat_of_nonneg hu.2.1.le]
    exact_mod_cast hy'
  have sol := u.prop_x
  rw [xint,yint] at sol
  exact_mod_cast (show (A:ℤ)*(A+1)=(D:ℤ)*t^2 by nlinarith only [sol])

theorem least_coordinate {D : ℕ} {u : Pell.Solution₁ (D:ℤ)} (hu : Pell.IsFundamental u)
    {x y : ℕ} (hx : 1<x) (eqn : x^2=1+D*y^2) : u.x.toNat≤x := by
  let v := Pell.Solution₁.mk (d := (D:ℤ)) x y (by
    have eq' : (x:ℤ)^2=1+(D:ℤ)*y^2 := by exact_mod_cast eqn
    omega)
  have vx : v.x=(x:ℤ) := rfl
  have le := hu.x_le_x (a := v) (vx ▸ (by exact_mod_cast hx))
  rw [vx] at le
  omega


theorem main : H1 → H2 → OMA.R_oeis_a349093_R1_H3_R1.H2 := by
  intro exc classif m D hm hd sf mem u hu
  dsimp only
  intro odd even big nonSq sq p q hp hq pq pm qm left right
  obtain ⟨A,t,hx,hy,prod⟩ := pell_neighbors hu odd even
  change 2*10^35<u.x.toNat at big
  change ¬IsSquare ((u.x.toNat+1)/2) at nonSq
  change (u.y.toNat/2)^2 ∣ P m / D at sq
  rw [hx] at big nonSq
  rw [hy,Nat.mul_div_cancel_left _ (by decide : 0<2)] at sq
  have dd := (Nat.mem_divisors.mp mem).1
  have divides : A*(A+1)∣P m := by
    rw [prod]
    exact (Nat.dvd_div_iff_mul_dvd dd).mp sq
  obtain ⟨a,b,r,s,d,ea,eb,et,hr,hs,cop,res1,res2,vals⟩ :=
    classif m A D t (by omega) (by omega) hd sf prod divides
  have bp : 1<b := by
    by_contra! hb
    have b1 : b=1 := by
      by_contra h
      have : b=0 := by omega
      simp [this] at eb
    have hmul : A+1=s*s := by simpa [b1,pow_two] using eb
    exact nonSq ⟨s,by omega⟩
  change 2*(p^(m-1).factorial.factorization p) ∣ u.x.toNat-1 at left
  change 2*(q^(m-1).factorial.factorization q) ∣ u.x.toNat+1 at right
  rw [hx,show 2*A+1-1=2*A by omega] at left
  rw [hx,show 2*A+1+1=2*(A+1) by omega] at right
  have lp := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) left
  have rq := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) right
  have least : ∀ x y : ℕ, 1<x → x^2=1+(a*b)*y^2 → 2*(a*r^2)+1≤x := by
    intro x y xp hxy
    rw [← ea,← hx]
    exact least_coordinate hu xp (d ▸ hxy)
  exact exc m a b r s hm (d ▸ hd) (d ▸ sf) (d ▸ mem) hr hs bp
    (ea ▸ eb) cop res1 res2 (ea ▸ big) (by rwa [← d,← et]) least p q hp hq pq pm qm
    ((vals p hp pm).1.mp lp) ((vals q hq qm).2.mp rq)

end OMA.R_oeis_a349093_R1_H3_R1_H2_R1
