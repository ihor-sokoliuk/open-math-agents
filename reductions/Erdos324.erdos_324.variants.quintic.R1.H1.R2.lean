import OMAReductions.R_Erdos324_erdos_324_variants_quintic_R1

-- Credit: @ihor-sokoliuk
/-!
# Arithmetic restrictions on all four triples of a quintic collision

Parent:
https://github.com/lefttosolve2/open-math-agents/pull/5432

Use the four signed terms a = x+h, b = y, c = -x, d = -(y+k).
Their sum D = h-k is positive. For each triple, subtract the sum of
its fifth powers from the fifth power of its sum. This gives three
linear factors and one quadratic factor, with a coefficient of five.

All four products must be multiples of D. At primes other than 1 modulo
five, one can test both divisibility by p and divisibility by D times p.
The second test also involves the omitted term.
-/

namespace OMA.R_Erdos324_erdos_324_variants_quintic_R1_H1_R2

/-- Test for one triple, with the omitted term d arbitrary. -/
def H1 : Prop :=
  ∀ a b c d : ℤ, a^5+b^5+c^5+d^5 = 0 →
    let D := a+b+c+d
    let N := 5*(a+b)*(a+c)*(b+c)*(a^2+b^2+c^2+a*b+a*c+b*c)
    D ≠ 0 → D ∣ N ∧
      ∀ p : ℕ, p.Prime → p % 5 ≠ 1 →
        ((p : ℤ) ∣ N ↔ (p : ℤ) ∣ D) ∧
        (D * (p : ℤ) ∣ N ↔ (p : ℤ) ∣ D ∧ (p : ℤ) ∣ 5*d)

/-- Only the subset passing all the simultaneous tests remains. -/
def H2 : Prop :=
  ∀ h k m x y : ℤ, 0 < k → k < h → (h : ZMod 5) = k → 0 ≤ x → x+h < y → m ^ 2 = h * k →
    5 * ((x+h)^2 + x^2) ≤ h^5 - k^5 →
    (let D := h-k
      let a := x+h
      let b := y
      let c := -x
      let d := -(y+k)
      let F := fun a b c : ℤ =>
        5*(a+b)*(a+c)*(b+c)*(a^2+b^2+c^2+a*b+a*c+b*c)
      let test := fun N u : ℤ => D ∣ N ∧
        ∀ p : ℕ, p.Prime → p % 5 ≠ 1 →
          ((p : ℤ) ∣ N ↔ (p : ℤ) ∣ D) ∧
          (D * (p : ℤ) ∣ N ↔ (p : ℤ) ∣ D ∧ (p : ℤ) ∣ 5*u)
      30 ∣ D ∧
      (∀ p : ℕ, p.Prime → p % 5 ≠ 1 →
        (p : ℤ) ∣ h*k*(y-x)*(y+k-x-h)*(x+h+y)*(x+y+k) → (p : ℤ) ∣ D) ∧
      test (F a b c) d ∧ test (F a b d) c ∧ test (F a c d) b ∧ test (F b c d) a) →
    (x+h)^5 - x^5 ≠ (y+k)^5 - y^5

/-- The three pair sums in each triple account together for all six
linear factors. No nonvanishing restriction on any of them is needed. -/
theorem six_forms {a b c d D : ℤ} {p : ℕ} (hp : p.Prime) :
    let F := fun a b c : ℤ =>
      5*(a+b)*(a+c)*(b+c)*(a^2+b^2+c^2+a*b+a*c+b*c)
    ((p : ℤ) ∣ F a b c → (p : ℤ) ∣ D) →
    ((p : ℤ) ∣ F a b d → (p : ℤ) ∣ D) →
    ((p : ℤ) ∣ F a c d → (p : ℤ) ∣ D) →
    (p : ℤ) ∣ (a+b)*(a+c)*(b+c)*(a+d)*(b+d)*(c+d) → (p : ℤ) ∣ D := by
  intro F abc abd acd h
  by_contra no
  have prime := Nat.prime_iff_prime_int.mp hp
  have misses (u v w : ℤ) (avoid : ¬ (p : ℤ) ∣ F u v w) :
      (¬ (p : ℤ) ∣ u+v) ∧ (¬ (p : ℤ) ∣ u+w) ∧ ¬ (p : ℤ) ∣ v+w := by
    unfold F at avoid
    simp only [prime.dvd_mul,not_or] at avoid
    exact ⟨avoid.1.1.1.2,avoid.1.1.2,avoid.1.2⟩
  obtain ⟨ab,ac,bc⟩ := misses _ _ _ (mt abc no)
  obtain ⟨_,ad,bd⟩ := misses _ _ _ (mt abd no)
  have cd := (misses _ _ _ (mt acd no)).2.2
  simp only [prime.dvd_mul,ab,ac,bc,ad,bd,cd,or_self] at h

/-- The fifth power fixes every residue modulo 30. -/
theorem thirty {a b c d : ℤ} (eq : a^5+b^5+c^5+d^5 = 0) : (30 : ℤ) ∣ a+b+c+d := by
  have id5 : ∀ z : ZMod 30, z^5 = z := by decide
  have h := congrArg (fun t : ℤ => (t : ZMod 30)) eq
  push_cast at h
  change ((30 : ℕ) : ℤ) ∣ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simpa only [id5] using h

/-- These restrictions do not depend on the square-product hypothesis,
the size bound or the ordering of the original bases. -/
theorem restrictions (one : H1) {h k x y : ℤ} (ne : h ≠ k)
    (eq : (x+h)^5 - x^5 = (y+k)^5 - y^5) :
    let D := h-k
    let a := x+h
    let b := y
    let c := -x
    let d := -(y+k)
    let F := fun a b c : ℤ =>
      5*(a+b)*(a+c)*(b+c)*(a^2+b^2+c^2+a*b+a*c+b*c)
    let test := fun N u : ℤ => D ∣ N ∧
      ∀ p : ℕ, p.Prime → p % 5 ≠ 1 →
        ((p : ℤ) ∣ N ↔ (p : ℤ) ∣ D) ∧
        (D * (p : ℤ) ∣ N ↔ (p : ℤ) ∣ D ∧ (p : ℤ) ∣ 5*u)
    30 ∣ D ∧
    (∀ p : ℕ, p.Prime → p % 5 ≠ 1 →
      (p : ℤ) ∣ h*k*(y-x)*(y+k-x-h)*(x+h+y)*(x+y+k) → (p : ℤ) ∣ D) ∧
    test (F a b c) d ∧ test (F a b d) c ∧ test (F a c d) b ∧ test (F b c d) a := by
  intro D a b c d F test
  have zero : a^5+b^5+c^5+d^5 = 0 := by
    unfold a b c d
    linear_combination eq
  have total : a+b+c+d = D := by unfold a b c d D; ring
  have check (u v w z : ℤ) (hs : u^5+v^5+w^5+z^5 = 0) (hd : u+v+w+z = D) :
      test (F u v w) z := by
    have nz : u+v+w+z ≠ 0 := hd.trans_ne (sub_ne_zero.mpr ne)
    unfold test
    rw [← hd]
    exact one u v w z hs nz
  have abc := check a b c d zero total
  have abd := check a b d c (by linear_combination zero) (by linear_combination total)
  have acd := check a c d b (by linear_combination zero) (by linear_combination total)
  have bcd := check b c d a (by linear_combination zero) (by linear_combination total)
  refine ⟨total ▸ thirty zero,?_,abc,abd,acd,bcd⟩
  intro p hp hr bad
  apply six_forms (a := a) (b := b) (c := c) (d := d) hp
    (abc.2 p hp hr).1.mp (abd.2 p hp hr).1.mp (acd.2 p hp hr).1.mp
  rw [show (a+b)*(a+c)*(b+c)*(a+d)*(b+d)*(c+d) =
      -(h*k*(y-x)*(y+k-x-h)*(x+h+y)*(x+y+k)) by unfold a b c d; ring]
  exact dvd_neg.mpr bad

theorem criterion (one : H1) : OMA.R_Erdos324_erdos_324_variants_quintic_R1.H1 ↔ H2 := by
  constructor
  · intro original h k m x y hk hlt mod5 hx hxy sq size _
    exact original h k m x y hk hlt mod5 hx hxy sq size
  intro filtered h k m x y hk hlt mod5 hx hxy sq size eq
  exact filtered h k m x y hk hlt mod5 hx hxy sq size
    (restrictions one hlt.ne' eq) eq

theorem main : H1 → H2 → OMA.R_Erdos324_erdos_324_variants_quintic_R1.H1 :=
  fun one => (criterion one).mpr

end OMA.R_Erdos324_erdos_324_variants_quintic_R1_H1_R2
