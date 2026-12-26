import OMAReductions.R_oeis_a393168_R1_H1_R1

/-! # Prime valuations and the correction for overlarge coordinates

Keep the odd branch of the parent reduction with its original cutoff and
short-divisor exclusions. For offset o=2j+1 the auxiliary two-square target
is (n+1)/4+j(j+1). A short list of one-coordinate square tests measures
the exact boundary loss in the large-offset range.
-/
namespace OMA.R_oeis_a393168_R1_H1_R1_H2_R1
open Finset

/-- Arithmetic coverage for the remaining odd offsets. -/
def H1 : Prop := ∀ n : ℕ, 32760<n → Squarefree n → n%4=3 →
  n%2=n.sqrt%2 → (n-(n.sqrt-1)^2).Prime →
  ((n-(n.sqrt-3)^2).Prime ∨ ∃ p : ℕ, p.Prime ∧ n-(n.sqrt-3)^2=3*p) →
  (∀ shift divisor : ℕ, shift%2=1 → divisor%2=1 → shift<divisor → 2*divisor≤n.sqrt →
    ¬ divisor ∣ n-(n.sqrt-shift)^2) →
  ∃ j : ℕ,
  let s := n.sqrt
  let o := 2*j+1
  let T := (n+1)/4+j*(j+1)
  let Δ := (s+1)^2-n
  let R := (range (T.sqrt+1)).filter fun b => (T-b^2).sqrt^2 = T-b^2
  let E := (range (((o^2-Δ)/4).sqrt+1)).filter fun b =>
    4*b^2+Δ≤o^2 ∧ (T-b^2).sqrt^2 = T-b^2
  2*o<s ∧ ((o^2<Δ ∧ ∀ q ∈ T.primeFactors, q%4=3 → Even (padicValNat q T)) ∨
    (Δ≤o^2 ∧ 2*E.card<R.card))

/-- The unrestricted and bounded ordered-pair counts differ by twice the
short boundary correction, and the two arithmetic tests are exact. -/
def H2 : Prop := ∀ n j : ℕ, n%4=3 → 2*(2*j+1)<n.sqrt →
  let s := n.sqrt
  let o := 2*j+1
  let T := (n+1)/4+j*(j+1)
  let Δ := (s+1)^2-n
  let R := (range (T.sqrt+1)).filter fun b => (T-b^2).sqrt^2 = T-b^2
  let E := (range (((o^2-Δ)/4).sqrt+1)).filter fun b =>
    4*b^2+Δ≤o^2 ∧ (T-b^2).sqrt^2 = T-b^2
  let A := ((range (T.sqrt+1)) ×ˢ (range (T.sqrt+1))).filter fun p =>
    p.1^2+p.2^2=T
  let B := A.filter fun p => 2*p.1 ≤ s ∧ 2*p.2 ≤ s
  n+o^2=4*T ∧
  (∀ x y : ℕ, x^2+y^2=T → (s<2*x ↔ 4*y^2+Δ≤o^2) ∧ ¬(s<2*x ∧ s<2*y)) ∧
  R.card=A.card ∧ R.card=B.card+2*E.card ∧
  ((∃ x y : ℕ, 2*x ≤ s ∧ 2*y ≤ s ∧ x^2+y^2=T) ↔ ((o^2<Δ ∧ ∀ q ∈ T.primeFactors, q%4=3 → Even (padicValNat q T)) ∨
    (Δ≤o^2 ∧ 2*E.card<R.card)))

theorem main : H1 → H2 → OMA.R_oeis_a393168_R1_H1_R1.H2 := by
  intro cover count n hn sf mod4 par p1 p3 short
  obtain ⟨j,limit,test⟩ := cover n hn sf mod4 par p1 p3 short
  obtain ⟨identity,_,_,_,criterion⟩ := count n j mod4 limit
  obtain ⟨x,y,hx,hy,he⟩ := criterion.mpr test
  exact ⟨x,y,2*j+1,hx,hy,by omega,limit,by rw [he]; exact identity⟩

/-- The parent's bounded representation implies the arithmetic coverage. -/
theorem converse (h : OMA.R_oeis_a393168_R1_H1_R1.H2) (count : H2) : H1 := by
  intro n hn sf mod4 par p1 p3 short
  obtain ⟨x,y,o,hx,hy,odd,small,rep⟩ := h n hn sf mod4 par p1 p3 short
  let j := o/2
  have oe : o=2*j+1 := by dsimp [j]; omega
  rw [oe] at small rep
  obtain ⟨identity,_,_,_,criterion⟩ := count n j mod4 small
  exact ⟨j,small,criterion.mp ⟨x,y,hx,hy,by omega⟩⟩

end OMA.R_oeis_a393168_R1_H1_R1_H2_R1
