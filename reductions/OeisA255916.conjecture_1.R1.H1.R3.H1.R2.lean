import OMAReductions.R_OeisA255916_conjecture_1_R1_H1_R3

/-!
# Complementary binary norms in the ternary representation problem

The local tests and squarefree hypotheses come from
@jmillertasirio's R1.H1.R3, which builds on @steveDOTdigital's R1.
-/
namespace OMA.R_OeisA255916_conjecture_1_R1_H1_R3_H1_R2
open scoped NumberTheorySymbols

/-- Find an admissible first coordinate with even inert-prime multiplicities
in its positive complementary value. -/
def H1 : Prop :=
  ∀ d : ℕ, d%210=1 → 210000000211<d → Squarefree d → ¬23∣d →
    (∀ q ∈ [13,17,19,23,29,37,41,47,83,101,107,109],
      ¬∃ t : ZMod q, t≠0 ∧ t^2= -2*(d:ℤ)) →
    (∀ g : ℤ, g=70 ∨ g=105 ∨ g=210 →
      ∃ p : ℕ, p.Prime ∧ p∣d ∧ J(-g | p)= -1) →
    (∃ p q : ℕ, p≠q ∧ (p.Prime ∧ p∣d ∧ J(-35 | p)= -1) ∧
      (q.Prime ∧ q∣d ∧ J(-35 | q)= -1)) →
    ∃ x : ℤ, ∃ m : ℕ, (x%35=1 ∨ x%35=6) ∧ 0 < m ∧
      (d:ℤ)=x^2+35*m ∧
      (∀ p : ℕ, p.Prime → (p%8=5 ∨ p%8=7) → Even (m.factorization p)) ∧
      ∀ p : ℕ, p.Prime → (p%8=5 ∨ p%8=7) → p∣d → ¬p∣35 → ¬(p:ℤ)∣x

/-- The sufficient direction of the binary norm criterion. -/
def H2 : Prop := ∀ m : ℕ, 0 < m →
  (∀ p : ℕ, p.Prime → (p%8=5 ∨ p%8=7) → Even (m.factorization p)) →
  ∃ y z : ℤ, y^2+2*z^2=m

theorem main : H1 → H2 → OMA.R_OeisA255916_conjecture_1_R1_H1_R3.H1 := by
  intro shift norm d hmod hlarge hsf h23 hloc hthree htwo
  obtain ⟨x,m,_,hm,eq,h,_⟩ := shift d hmod hlarge hsf h23 hloc hthree htwo
  obtain ⟨y,z,rep⟩ := norm m hm h
  exact ⟨x,y,z,by linarith⟩

end OMA.R_OeisA255916_conjecture_1_R1_H1_R3_H1_R2
