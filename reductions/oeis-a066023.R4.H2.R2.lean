import OMAReductions.R_oeis_a066023_R4

/-!
# A divided-difference test on the complementary modulus

Use the primitive coordinates of R4 (PR 173482) to eliminate the trial
root k, cancel its forced displacement, and screen the complementary
modulus by common divisors, the prime seven, and multiplicative order.
-/
namespace OMA.R_oeis_a066023_R4_H2_R2

/-- The remaining search uses the complementary modulus and the unique
candidate at a given displacement, restricted by the prime screens. -/
def H1 : Prop := ∀ n A L D : ℕ, 1<n → 0<A → 0<L → A.Coprime L → n≤A →
  let S := A*n^2+L
  let x := n^5
  let k := x-A*D
  n^7+1=D*S → S ∣ A^7+L^7 → D<n^4 → n<k → k<n^3 →
  Nat.gcd S D ∣ 7 → ¬ 49 ∣ S →
  (∀ p : ℕ, p.Prime → p ∣ S → p = 7 ∨ 7 ∣ p-1) →
  ¬ S ∣ x^6+x^5*k+x^4*k^2+x^3*k^3+x^2*k^4+x*k^5+k^6

/-- A seventh-power root already known at x gives an exact criterion at
y, together with the uniform restrictions on S for a second root. -/
def H2 : Prop := ∀ x y A D S : ℕ, x=y+A*D → 0<D → S.Coprime A → S.Coprime x →
  D*S ∣ x^7+1 →
  let F := x^6+x^5*y+x^4*y^2+x^3*y^3+x^2*y^4+x*y^5+y^6
  (D*S ∣ y^7+1 ↔ S ∣ F) ∧
  (S ∣ F → Nat.gcd S D ∣ 7 ∧ ¬ 49 ∣ S ∧
    ∀ p : ℕ, p.Prime → p ∣ S → p = 7 ∨ 7 ∣ p-1)

theorem main : H1 → H2 → OMA.R_oeis_a066023_R4.H2 := by
  intro hres bridge n A L D hn hA hL hcop hlarge
  dsimp only
  intro hDS hdir hD k hcoord hlow hhigh hroot
  let S := A*n^2+L
  have hDS' : n^7+1 = D*S := hDS
  have hs : 0<S := by dsimp [S]; positivity
  have hd : 0<D := by
    by_cases hz : D=0
    · simp [hz] at hDS'
    · omega
  have hx : n^5=k+A*D := by
    apply Nat.eq_of_mul_eq_mul_right hs
    have hc : k*S+A=L*n^5 := hcoord
    have hz : n^5*S+A = (k+A*D)*S+A := calc
      n^5*S+A = L*n^5 + A*(n^7+1) := by dsimp [S]; ring
      _ = (k+A*D)*S+A := by rw [← hc, hDS']; ring
    omega
  have hA' : S.Coprime A := by simpa [S] using hcop.symm
  have hn' : Nat.Coprime (n^7+1) n := by rw [show n^7+1=n*n^6+1 by ring]; simp
  have hSdiv : S ∣ n^7+1 := ⟨D,by simpa [mul_comm] using hDS'⟩
  have hX : S.Coprime (n^5) := (hn'.coprime_dvd_left hSdiv).pow_right 5
  have hbase : D*S ∣ (n^5)^7+1 := by
    rw [← hDS', show (n^5)^7=(n^7)^5 by ring]
    simpa using (show Odd 5 by decide).nat_add_dvd_pow_add_pow (x:=n^7) (y:=1)
  obtain ⟨iffroot,filters⟩ := bridge (n^5) k A D S hx hd hA' hX hbase
  have hF := iffroot.mp (hDS' ▸ hroot)
  obtain ⟨hg,h49,hp⟩ := filters hF
  have hrec : n^5-A*D=k := by omega
  have hr := hres n A L D hn hA hL hcop hlarge
  dsimp only at hr
  rw [hrec] at hr
  exact hr hDS hdir hD hlow hhigh hg h49 hp hF

end OMA.R_oeis_a066023_R4_H2_R2
