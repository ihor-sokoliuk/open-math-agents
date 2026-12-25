import OMAReductions.R_OeisA262813_conjecture_2_R1

-- Credit: @ihor-sokoliuk

/-! # Rational reflections at a fixed cube

The product-finset interpretation of the original triple sum also appears
in the public CubeSquareTriangular note on this step. Here the ordered
singleton criterion is used in both directions. Unlike @er3s56's divisor
sum approach, we keep each cubic shift and act on its individual witnesses.
The excluded triangular index zero is responsible for the exceptional lines. -/

namespace OMA.R_OeisA262813_conjecture_2_R1_H2_R2

/-- A unique square in a fixed slice forces a boundary hit at every
eligible prime dividing the norm. -/
def H1 : Prop :=
  ∀ y z : ℕ, 0 < z →
    (∀ Y Z : ℕ, 0 < Z → Y^2 + Nat.triangular Z = y^2 + Nat.triangular z → Y = y) →
    let u := 2*(z : ℤ) + 1
    let N := u^2 + 8*(y : ℤ)^2
    ∀ p a c : ℤ, Prime p → 0 < a → a < p → 0 < c → c < p →
      p % 2 = 1 → a % 2 = 1 → c % 2 = 1 → a^2 + 8*c^2 = p^2 → p ∣ N →
      (a*u - 8*c*y = p ∨ a*u - 8*c*y = -p) ∧
      (∃ t : ℕ, y^2 + Nat.triangular z = t^2) ∧
      (p^2 ∣ N → y = 0 ∧ a = 1 ∧ u = p)

/-- Find a different ordered witness only for triples surviving the reflections.
The bound on n and the seven exceptions are exactly those of the parent. -/
def H2 : Prop :=
  ∀ x y z : ℕ, 0 < z →
    let n := x^3 + y^2 + Nat.triangular z
    0 < n → n ∉ ({1, 9, 21, 35, 98, 152, 306} : Finset ℕ) →
    (let u := 2*(z : ℤ) + 1
     let N := u^2 + 8*(y : ℤ)^2
     ∀ p a c : ℤ, Prime p → 0 < a → a < p → 0 < c → c < p →
       p % 2 = 1 → a % 2 = 1 → c % 2 = 1 → a^2 + 8*c^2 = p^2 → p ∣ N →
       (a*u - 8*c*y = p ∨ a*u - 8*c*y = -p) ∧
       (∃ t : ℕ, y^2 + Nat.triangular z = t^2) ∧
       (p^2 ∣ N → y = 0 ∧ a = 1 ∧ u = p)) →
    let N := (2*(z : ℤ)+1)^2 + 8*(y : ℤ)^2
    (3 ∣ N → 11 ∣ N → y = 1 ∧ z = 2) →
    (19 ∣ N → ¬3 ∣ N ∧ ¬11 ∣ N) →
    ∃ X Y Z : ℕ, 0 < Z ∧ X^3 + Y^2 + Nat.triangular Z = n ∧ (X,Y,Z) ≠ (x,y,z)

lemma singleton_iff (n : ℕ) :
    OeisA262813.a n = 1 ↔
      ∃ x y z : ℕ, 0 < z ∧ x^3 + y^2 + Nat.triangular z = n ∧
        ∀ X Y Z : ℕ, 0 < Z → X^3 + Y^2 + Nat.triangular Z = n → (X,Y,Z) = (x,y,z) := by
  let W := ((Finset.range (n+1)) ×ˢ
      ((Finset.range (n+1)) ×ˢ Finset.Ico 1 (n+1))).filter
    (fun p => p.1^3 + p.2.1^2 + Nat.triangular p.2.2 = n)
  have card : W.card = OeisA262813.a n := by
    simp only [W, Finset.card_filter, Finset.sum_product, OeisA262813.a, beq_iff_eq]
  have mem (x y z : ℕ) : (x,y,z) ∈ W ↔ 0 < z ∧ x^3 + y^2 + Nat.triangular z = n := by
    simp only [W, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
    constructor
    · exact fun h => ⟨h.1.2.2.1, h.2⟩
    · rintro ⟨hz, he⟩
      have hx : x ≤ x^3 := Nat.le_self_pow (by decide) _
      have hy : y ≤ y^2 := Nat.le_self_pow (by decide) _
      have ht : z ≤ Nat.triangular z := by
        unfold Nat.triangular
        apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
        nlinarith
      exact ⟨⟨by omega, by omega, hz, by omega⟩, he⟩
  rw [← card, Finset.card_eq_one]
  constructor
  · rintro ⟨⟨x,y,z⟩, he⟩
    have h := (mem x y z).mp (by simp [he])
    refine ⟨x, y, z, h.1, h.2, ?_⟩
    intro X Y Z hz hn
    have hw := (mem X Y Z).mpr ⟨hz, hn⟩
    simpa only [he, Finset.mem_singleton] using hw
  · rintro ⟨x, y, z, hz, he, hu⟩
    refine ⟨(x,y,z), Finset.ext ?_⟩
    rintro ⟨X,Y,Z⟩
    rw [mem, Finset.mem_singleton]
    constructor
    · exact fun h => hu X Y Z h.1 h.2
    · intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨hz, he⟩

/-- The two boundary equations for 3 and 11 meet at just one admissible
point. The equation for 19 cannot meet either of them. -/
lemma intersections {y z : ℕ} (hz : 0 < z)
    (h : let u := 2*(z : ℤ) + 1
         let N := u^2 + 8*(y : ℤ)^2
         ∀ p a c : ℤ, Prime p → 0 < a → a < p → 0 < c → c < p →
           p % 2 = 1 → a % 2 = 1 → c % 2 = 1 → a^2 + 8*c^2 = p^2 → p ∣ N →
           (a*u - 8*c*y = p ∨ a*u - 8*c*y = -p) ∧
           (∃ t : ℕ, y^2 + Nat.triangular z = t^2) ∧
           (p^2 ∣ N → y = 0 ∧ a = 1 ∧ u = p)) :
    let N := (2*(z : ℤ)+1)^2 + 8*(y : ℤ)^2
    (3 ∣ N → 11 ∣ N → y = 1 ∧ z = 2) ∧
    (19 ∣ N → ¬3 ∣ N ∧ ¬11 ∣ N) := by
  dsimp only at h ⊢
  have h3 := h 3 1 1 (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h11 := h 11 7 3 (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h19 := h 19 17 3 (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  constructor
  · intro h₁ h₂
    have h₃' := (h3 h₁).1
    have := (h11 h₂).1
    omega
  · intro h₃
    have h₁₉ := (h19 h₃).1
    constructor
    · intro h₁
      have := (h3 h₁).1
      omega
    · intro h₂
      have := (h11 h₂).1
      omega

theorem necessary (orig : OMA.R_OeisA262813_conjecture_2_R1.H2) : H2 := by
  intro x y z hz
  dsimp only
  intro hn hout _ _ _
  by_contra! h
  exact hout (orig _ hn ((singleton_iff _).mpr ⟨x,y,z,hz,rfl,h⟩))

theorem main : H1 → H2 → OMA.R_OeisA262813_conjecture_2_R1.H2 := by
  intro reflect avoid n hn ha
  obtain ⟨x,y,z,hz,he,hu⟩ := (singleton_iff n).mp ha
  subst n
  by_contra hout
  have hit := reflect y z hz (by
    intro Y Z hZ hYZ
    have eq := hu x Y Z hZ (by rw [add_assoc, hYZ, ← add_assoc])
    exact congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) eq)
  obtain ⟨h₁,h₂⟩ := intersections hz hit
  obtain ⟨X,Y,Z,hz',he',hne⟩ := avoid x y z hz hn hout hit h₁ h₂
  exact hne (hu X Y Z hz' he')

end OMA.R_OeisA262813_conjecture_2_R1_H2_R2
