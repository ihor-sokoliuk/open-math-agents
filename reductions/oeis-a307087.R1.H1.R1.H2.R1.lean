import OMAReductions.R_oeis_a307087_R1_H1_R1

/-! # Bounded small terms in four consecutive positions

The quotient of one division controls the smaller input, and a second small
term at distance two or three bounds the intervening term. Use disjoint
input pairs for the two quotient samples. The starting family and all five
exclusions are inherited from the [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a307087.R1.H1.R1.lean).
-/
namespace OMA.R_oeis_a307087_R1_H1_R1_H2_R1
open Filter OMA.S_oeis_a307087

/-- Two division quotients taken two steps apart stay simultaneously bounded
at arbitrarily late indices. -/
def H1 : Prop := ∀ k : ℕ, k%5≠0 → k%275≠203 → k%1260≠892 → k%1260≠1172 → k%3025≠2898 →
  ∃ B : ℕ, ∃ᶠ j : ℕ in atTop,
    let p := step^[j] (2*k+2,3*k+4)
    let r := step^[2] p
    p.2*p.1/(p.2+p.1+1) ≤ B ∧ r.2*r.1/(r.2+r.1+1) ≤ B

/-- Explicit local spacing, quotient control, and a bounded pair within
three steps of any four-term window containing two small entries. -/
def H2 : Prop :=
  let r := fun a b : ℕ => b*a%(b+a+1)
  let q := fun a b : ℕ => b*a/(b+a+1)
  let W := fun B a b c d : ℕ => (a≤B ∧ (b≤B ∨ c≤B ∨ d≤B)) ∨
      (b≤B ∧ (c≤B ∨ d≤B)) ∨ (c≤B ∧ d≤B)
  (∀ a b B : ℕ, 0<a → a≤B → (r a b≤B ∨ r b (r a b)≤B) → b≤(B+2)^4+4*B) ∧
  (∀ a b : ℕ, q a b ≤ min a b ∧ min a b ≤ 2*q a b+2) ∧
  (∀ a b B : ℕ, W B a b (r a b) (r b (r a b)) →
    ∃ i : ℕ, i≤3 ∧ (step^[i] (a,b)).1+(step^[i] (a,b)).2 ≤ (B+2)^4+5*B)

/-- For any initial pair, a frequent four-term window containing any two
small entries is equivalent to frequent bounded pair returns. -/
theorem window_iff (cert : H2) (u : ℕ×ℕ) :
    (∃ B : ℕ, ∃ᶠ j : ℕ in atTop,
      let p := step^[j] u
      let z := step^[2] p
      (fun B a b c d : ℕ => (a≤B ∧ (b≤B ∨ c≤B ∨ d≤B)) ∨
      (b≤B ∧ (c≤B ∨ d≤B)) ∨ (c≤B ∧ d≤B)) B p.1 p.2 z.1 z.2) ↔
    ∃ B : ℕ, ∃ᶠ j : ℕ in atTop, (step^[j] u).1+(step^[j] u).2 ≤ B := by
  constructor
  · rintro ⟨B,h⟩
    refine ⟨(B+2)^4+5*B,?_⟩
    rw [frequently_atTop] at h ⊢
    intro N
    obtain ⟨j,hj,window⟩ := h N
    let p := step^[j] u
    obtain ⟨i,_,small⟩ := cert.2.2 p.1 p.2 B window
    exact ⟨i+j,by omega,by simpa [Function.iterate_add_apply,p] using small⟩
  · rintro ⟨B,h⟩
    refine ⟨B,h.mono ?_⟩
    intro j hj
    exact Or.inl ⟨by omega,Or.inl (by omega)⟩

theorem main : H1 → H2 → OMA.R_oeis_a307087_R1_H1_R1.H2 := by
  intro sparse cert k m1 m2 m3 m4 m5
  obtain ⟨B,h⟩ := sparse k m1 m2 m3 m4 m5
  apply (window_iff cert _).mp
  refine ⟨2*B+2,h.mono ?_⟩
  intro j bounds
  let p := step^[j] (2*k+2,3*k+4)
  let z := step^[2] p
  obtain ⟨q1,q2⟩ := bounds
  change p.2*p.1/(p.2+p.1+1)≤B at q1
  change z.2*z.1/(z.2+z.1+1)≤B at q2
  have one := (cert.2.1 p.1 p.2).2
  have two := (cert.2.1 z.1 z.2).2
  dsimp only at one two
  change (p.1≤2*B+2 ∧ (p.2≤2*B+2 ∨ z.1≤2*B+2 ∨ z.2≤2*B+2)) ∨
    (p.2≤2*B+2 ∧ (z.1≤2*B+2 ∨ z.2≤2*B+2)) ∨ (z.1≤2*B+2 ∧ z.2≤2*B+2)
  omega

/-- Bounded pair returns yield the sparse quotient test with the same bound. -/
theorem converse (h : OMA.R_oeis_a307087_R1_H1_R1.H2) (cert : H2) : H1 := by
  intro k m1 m2 m3 m4 m5
  obtain ⟨B,hB⟩ := h k m1 m2 m3 m4 m5
  refine ⟨B,hB.mono ?_⟩
  intro j hj
  let p := step^[j] (2*k+2,3*k+4)
  let z := step^[2] p
  change p.1+p.2≤B at hj
  change p.2*p.1/(p.2+p.1+1)≤B ∧ z.2*z.1/(z.2+z.1+1)≤B
  have first := (cert.2.1 p.1 p.2).1
  have second := (cert.2.1 z.1 z.2).1
  dsimp only at first second
  have small : z.1≤p.1+p.2 := by
    change p.2*p.1%(p.2+p.1+1)≤p.1+p.2
    have := Nat.mod_lt (p.2*p.1) (by omega : 0<p.2+p.1+1)
    omega
  omega

end OMA.R_oeis_a307087_R1_H1_R1_H2_R1
