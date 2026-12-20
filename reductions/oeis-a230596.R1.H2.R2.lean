import OMAReductions.R_oeis_a230596_R1

/-!
# A230596, the progression 7 mod 15 via x = 6

Set S = n - 6. The equation for x = 6 takes the form
(2t+1)^2 + 12(z-y)^2 = 1 + 12S^2. This is the coefficient-12
counterpart of the coefficient-6 norm used in the sibling reduction
oeis-a230596.R1.H3.R1 (see its norm_triangles and assemble_three).
Here the two small coordinates 1 and 3 can both move to first place.
The other ordering exceptions give three explicit quadratic sequences.

Credit: @ihor-sokoliuk
-/

namespace OMA.R_oeis_a230596_R1_H2_R2

/-- Inputs where the coefficient-12 norm is prime. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 15 = 7 → 7 < n → (1 + 12 * (n-6)^2).Prime →
    ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*y*z = t*(t+1)/2 ∧ p.Prime ∧ p ≠ 2 ∧ 8*x+1 = p^2

/-- The sparse ordering exceptions from y = 2, 4 or 5. -/
def H2 : Prop :=
  ∀ h w : ℕ, (h = 2 ∨ h = 4 ∨ h = 5) → 1 ≤ w →
    (w^2 - 1) % (48*h) = 0 →
    let n := 6 + h + (w^2-1)/(48*h)
    n % 15 = 7 → 7 < n →
    ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*y*z = t*(t+1)/2 ∧ p.Prime ∧ p ≠ 2 ∧ 8*x+1 = p^2

/-- A nontrivial second representation of each composite norm. -/
def H3 : Prop :=
  ∀ S : ℕ, 0 < S → ¬ (1+12*S^2).Prime →
    ∃ A B : ℕ, 1 < A ∧ A^2+12*B^2 = 1+12*S^2

lemma norm_parity {A B S : ℕ} (he : A^2 + 12*B^2 = 1 + 12*S^2) :
    A%2 = 1 ∧ B%2 = S%2 := by
  have odd : A%2 = 1 := by
    have hp := Nat.two_dvd_mul_add_one A
    rw [mul_add,mul_one,← pow_two] at hp
    omega
  have ha : A^2 = 4*((A/2)*(A/2+1))+1 := by
    have h : A = 2*(A/2)+1 := by omega
    conv_lhs => rw [h]
    ring
  have hA := Nat.two_dvd_mul_add_one (A/2)
  have hB := Nat.two_dvd_mul_add_one B
  have hS := Nat.two_dvd_mul_add_one S
  rw [mul_add,mul_one,← pow_two] at hB hS
  omega

lemma triangle {A B S : ℕ} (ha : 1 < A) (he : A^2 + 12*B^2 = 1 + 12*S^2) :
    ∃ y z t : ℕ, 0 < y ∧ y ≤ z ∧ y + z = S ∧ 12*y*z = t*(t+1) := by
  obtain ⟨ho,hp⟩ := norm_parity he
  have hlt : B < S := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2]
  let y := (S-B)/2
  let t := A/2
  have hS : S = 2*y+B := by unfold y; omega
  have hA : A = 2*t+1 := by unfold t; omega
  refine ⟨y,y+B,t,by omega,by omega,by omega,?_⟩
  rw [hS,hA] at he
  nlinarith

lemma reordered {n y z t : ℕ} (hn : 22 ≤ n) (hs : 6+y+z=n) (hy : 0 < y)
    (ho : y ≤ z) (ht : 12*y*z=t*(t+1)) (hsmall : ¬ (y=2 ∨ y=4 ∨ y=5)) :
    ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*y*z = t*(t+1)/2 ∧ p.Prime ∧ p ≠ 2 ∧ 8*x+1 = p^2 := by
  have hprod : 6*y*z = t*(t+1)/2 :=
    OMA.R_oeis_a230596_R1.tri_eq _ _ (by rw [← ht]; ring)
  have hc : y = 1 ∨ y = 3 ∨ 6 ≤ y := by omega
  rcases hc with rfl | rfl | h
  · exact ⟨1,6,z,3,t,by omega,by omega,by omega,by omega,
      by rw [mul_comm 1 6]; exact hprod,by decide,by decide,by decide⟩
  · exact ⟨3,6,z,5,t,by omega,by omega,by omega,by omega,
      by rw [mul_comm 3 6]; exact hprod,by decide,by decide,by decide⟩
  · exact ⟨6,y,z,7,t,by omega,h,ho,hs,hprod,by decide,by decide,by decide⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a230596_R1.H2 := by
  intro h1 h2 h3 n hmod hn
  by_cases h : (1+12*(n-6)^2).Prime
  · exact h1 n hmod hn h
  obtain ⟨A,B,ha,he⟩ := h3 (n-6) (by omega) h
  obtain ⟨y,z,t,hy,ho,hs,ht⟩ := triangle ha he
  by_cases hsmall : y=2 ∨ y=4 ∨ y=5
  · have hsq : (2*t+1)^2-1 = 48*y*z := by
      have : (2*t+1)^2 = 48*y*z+1 := by nlinarith
      omega
    have hw : ((2*t+1)^2-1) % (48*y) = 0 := by rw [hsq]; simp
    have hq : 6+y+((2*t+1)^2-1)/(48*y) = n := by
      rw [hsq, Nat.mul_div_cancel_left _ (by positivity)]
      omega
    have hh := h2 y (2*t+1) hsmall (by omega) hw
    dsimp only at hh
    rw [hq] at hh
    exact hh hmod hn
  · exact reordered (by omega) (by omega) hy ho ht hsmall

end OMA.R_oeis_a230596_R1_H2_R2
