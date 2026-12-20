import OMAReductions.R_oeis_a287116_R1
import Mathlib

/-!
# One bounded shift for A287116 on multiples of four

Credit: @ihor-sokoliuk

For n = 4s write d = 4u, M = abr, a+b = 4ut and order a ≤ b.
Equal factors are equivalent to 4u² dividing s+u for some positive u.
For unequal factors use v = ra². The divisor q = 4rat−1 of s+v
satisfies 16v | (q+1)², and the shift obeys v ≤ 4(s−v)².

Pattern A of https://github.com/lefttosolve2/open-math-agents/pull/235288
suggests using the shift ra². Here a square divisibility and gcd normalization
recover the parameters from that shift, and necessity gives a bounded search.
-/

namespace OMA.R_oeis_a287116_R1_H1_R2

open OMA.S_oeis_a287116

/-- The remaining arithmetic input. Exclude diagonal witnesses first,
then find one divisor at a bounded positive shift. -/
def H1 : Prop :=
  ∀ s : ℕ, 0 < s → (s%4 = 0 ∨ s%4 = 1) → ¬ IsSquare s → s ≠ 72 → s ≠ 84 →
    (∀ q : ℕ, q ∣ 4*s+1 → q%4 ≠ 3) → (∀ q : ℕ, q ∣ s+1 → q%4 ≠ 3) →
    (∀ u : ℕ, 0 < u → 4*u^2 ≤ s+u → ¬ 4*u^2 ∣ s+u) →
    ∃ v q : ℕ, 0 < v ∧ v < s ∧ v ≤ 4*(s-v)^2 ∧ q ∣ s+v ∧ 16*v ∣ (q+1)^2

/-- Normalize a divisibility by a square. The coprime parameters give the
reduced ratio of v to w/c. -/
def H2 : Prop :=
  ∀ c v w : ℕ, 0 < c → 0 < v → 0 < w →
    (c^2*v ∣ w^2 ↔ ∃ a r t : ℕ, 0 < a ∧ 0 < r ∧ 0 < t ∧ a.Coprime t ∧
      v = r*a^2 ∧ w = c*r*a*t)

lemma diagonal {s u : ℕ} (hu : 0 < u) (div : 4*u^2 ∣ s+u) : Rep (4*s) := by
  refine ⟨2*u,2*u,s+u,4*u,by positivity,by positivity,by positivity,by positivity,
    by ring,?_,?_⟩
  · rwa [show 2*u*(2*u) = 4*u^2 by ring]
  · rw [show 2*u + 2*u = 4*u by ring]

lemma shifted (normalize : H2) {s v q : ℕ} (hv : 0 < v)
    (div : q ∣ s+v) (square : 16*v ∣ (q+1)^2) : Rep (4*s) := by
  obtain ⟨a,r,t,ha,hr,ht,_,va,hq⟩ :=
    (normalize 4 v (q+1) (by decide) hv (by omega)).mp square
  obtain ⟨u,qu⟩ := div
  have hu : 0 < u := by
    by_contra! z
    rw [show u = 0 by omega,mul_zero] at qu
    omega
  have key : r*a*(4*u*t) = s+u + r*a*a := by
    calc
      _ = (q+1)*u := by rw [hq]; ring
      _ = _ := by rw [add_mul,← qu,va]; ring
  have lt : a < 4*u*t := by
    by_contra! bad
    have := Nat.mul_le_mul_left (r*a) bad
    omega
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le lt.le
  have pos : 0 < b := by omega
  rw [hb,mul_add] at key
  refine ⟨a,b,s+u,4*u,ha,pos,by positivity,by positivity,by ring,⟨r,?_⟩,⟨t,hb.symm⟩⟩
  calc
    _ = r*a*b := by omega
    _ = _ := by ring

lemma shift_bound {s u a b r : ℕ} (ha : 0 < a) (ab : a < b)
    (hr : 0 < r) (M : s+u = r*a*b) (le : 4*u ≤ a+b) :
    r*a^2 < s ∧ r*a^2 ≤ 4*(s-r*a^2)^2 := by
  have base : a ≤ r*a := by simpa using Nat.mul_le_mul_right a hr
  have strong : 4*(r*a^2) + 2*(r*a) ≤ 4*s+1 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ b by omega)
    have hj : j ≤ r*a*j := by
      simpa using Nat.mul_le_mul_right j (show 1 ≤ r*a by omega)
    linarith only [M,le,base,hj,Nat.zero_le j]
  have sq : r*a^2 = r*a*a := by ring
  have lin : r*a ≤ 2*(s-r*a^2) := by omega
  have pos : 0 < r*a := by positivity
  refine ⟨by omega,?_⟩
  calc
    _ = r*a*a := sq
    _ ≤ r*a*(r*a) := Nat.mul_le_mul_left _ base
    _ ≤ 2*(s-r*a^2)*(2*(s-r*a^2)) := Nat.mul_le_mul lin lin
    _ = _ := by ring

/-- Every representation supplies either a diagonal divisor or a bounded shift. -/
lemma necessary {s : ℕ} (rep : Rep (4*s)) :
    (∃ u : ℕ, 0 < u ∧ 4*u^2 ≤ s+u ∧ 4*u^2 ∣ s+u) ∨
    ∃ v q : ℕ, 0 < v ∧ v < s ∧ v ≤ 4*(s-v)^2 ∧ q ∣ s+v ∧ 16*v ∣ (q+1)^2 := by
  obtain ⟨x,y,M,d,hx,hy,hM,hd,eq,⟨r,mr⟩,⟨t,dt⟩⟩ := rep
  have hr : 0 < r := by
    by_contra! bad
    rw [show r = 0 by omega, mul_zero] at mr
    omega
  have ht : 0 < t := by
    by_contra! bad
    rw [show t = 0 by omega, mul_zero] at dt
    omega
  obtain ⟨u,rfl⟩ : ∃ u, d = 4*u := ⟨d/4,by omega⟩
  have hu : 0 < u := by omega
  obtain ⟨a,b,ha,ord,prod,sum⟩ :
      ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ s+u = r*a*b ∧ a+b = 4*u*t := by
    have ident : s+u = M := by omega
    rcases le_total x y with xy|yx
    · exact ⟨x,y,hx,xy,by rw [ident,mr]; ring,dt⟩
    · exact ⟨y,x,hy,yx,by rw [ident,mr]; ring,by rwa [add_comm]⟩
  rcases ord.eq_or_lt with same|ab
  · left
    subst b
    have half : a = 2*u*t := by linarith only [sum]
    have div : 4*u^2 ∣ s+u := ⟨r*t^2,by rw [prod,half]; ring⟩
    exact ⟨u,hu,Nat.le_of_dvd (by omega) div,div⟩
  · right
    have le : 4*u ≤ a+b := by
      rw [sum]
      exact Nat.le_mul_of_pos_right _ ht
    obtain ⟨small,bound⟩ := shift_bound ha ab hr prod le
    let q := 4*r*a*t-1
    have hq : q+1 = 4*r*a*t := Nat.sub_add_cancel (show 0 < 4*r*a*t by positivity)
    refine ⟨r*a^2,q,by positivity,small,bound,⟨u,?_⟩,⟨r*t^2,?_⟩⟩
    · have h : (q+1)*u = s+r*a^2+u := by
        calc
          _ = r*a*(a+b) := by rw [hq,sum]; ring
          _ = _ := by rw [mul_add,← prod]; ring
      rw [add_mul,one_mul] at h
      omega
    · rw [hq]
      ring

/-- An exact finite search on the quarter input. -/
theorem criterion (normalize : H2) (s : ℕ) :
    Rep (4*s) ↔
    (∃ u : ℕ, 0 < u ∧ 4*u^2 ≤ s+u ∧ 4*u^2 ∣ s+u) ∨
    ∃ v q : ℕ, 0 < v ∧ v < s ∧ v ≤ 4*(s-v)^2 ∧ q ∣ s+v ∧ 16*v ∣ (q+1)^2 := by
  refine ⟨necessary,?_⟩
  rintro (⟨u,hu,_,div⟩|⟨v,q,hv,_,_,div,sq⟩)
  · exact diagonal hu div
  · exact shifted normalize hv div sq

/-- The two inputs reported after the parameter-20 search in PR 235288
start infinite progressions with fixed shift certificates. -/
lemma progressions (normalize : H2) (j : ℕ) :
    Rep (1648836 + 3020*j) ∧ Rep (13312800 + 37292*j) := by
  constructor
  · rw [show 1648836 + 3020*j = 4*(412209 + 755*j) by ring]
    exact shifted normalize (v := 21) (q := 755) (by decide) ⟨546+j,by ring⟩ (by decide)
  · rw [show 13312800 + 37292*j = 4*(3328200 + 9323*j) by ring]
    exact shifted normalize (v := 111) (q := 9323) (by decide) ⟨357+j,by ring⟩ (by decide)

theorem main : H1 → H2 → OMA.R_oeis_a287116_R1.H1 := by
  intro remaining normalize n h4 h16 ns h288 h336 h1 h4'
  obtain ⟨s,rfl⟩ : ∃ s, n = 4*s := ⟨n/4,by omega⟩
  have non : ¬ IsSquare s := by
    rintro ⟨z,hz⟩
    exact ns ⟨2*z,by rw [hz]; ring⟩
  have hs : 0 < s := by
    by_contra! bad
    exact non ⟨0,by omega⟩
  have no : ∀ q : ℕ, q ∣ s+1 → q%4 ≠ 3 := by
    intro q hq
    apply h4'
    rw [show 4*s+4 = 4*(s+1) by ring]
    exact dvd_mul_of_dvd_right hq _
  have res : s%4 = 0 ∨ s%4 = 1 := by
    have := no (s+1) dvd_rfl
    omega
  apply (criterion normalize s).mpr
  by_cases diag : ∃ u : ℕ, 0 < u ∧ 4*u^2 ≤ s+u ∧ 4*u^2 ∣ s+u
  · exact Or.inl diag
  exact Or.inr (remaining s hs res non (by omega) (by omega) h1 no
    (fun u hu bound div => diag ⟨u,hu,bound,div⟩))

end OMA.R_oeis_a287116_R1_H1_R2

