import OMAReductions.R_oeis_a393168_R1_H1_R1_H2_R1

/-! # Exact removal of overlarge two-square coordinates

The auxiliary finite sets count ordered pairs of natural numbers, including
both orders and zero coordinates. Their boundaries use the integer square
root from the original formulation:
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a393168.lean
-/
open Finset
namespace BoundedTwoSquares

private def pairs (T : ℕ) := ((range (T.sqrt+1)) ×ˢ (range (T.sqrt+1))).filter
  fun p => p.1^2+p.2^2=T
private def allTests (T : ℕ) := (range (T.sqrt+1)).filter fun b => (T-b^2).sqrt^2=T-b^2
private def exceptionTests (o Δ T : ℕ) := (range (((o^2-Δ)/4).sqrt+1)).filter fun b =>
  4*b^2+Δ≤o^2 ∧ (T-b^2).sqrt^2=T-b^2

private lemma pairMem {p : ℕ × ℕ} {T : ℕ} : p∈pairs T ↔ p.1^2+p.2^2=T := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_sqrt'.mpr (by omega))),mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_sqrt'.mpr (by omega)))⟩,he⟩

private lemma partner {a b T : ℕ} (he : a^2+b^2=T) : (T-b^2).sqrt=a := by
  rw [←he,Nat.add_sub_cancel,Nat.sqrt_eq']

private lemma allMem {b T : ℕ} : b∈allTests T ↔
    (T-b^2).sqrt^2+b^2=T := by
  constructor
  · intro h
    obtain ⟨hh,eq⟩ := mem_filter.mp h
    have bound := Nat.le_sqrt'.mp (Nat.le_of_lt_succ (mem_range.mp hh))
    omega
  · intro he
    apply mem_filter.mpr
    have bb : b^2≤T := by omega
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr bb)),by omega⟩

private lemma fullCount (T : ℕ) : (allTests T).card=(pairs T).card := by
  refine card_bij' (fun b _ => ((T-b^2).sqrt,b)) (fun p _ => p.2) ?_ ?_ ?_ ?_
  · intro b hb; exact pairMem.mpr (allMem.mp hb)
  · intro p hp
    apply allMem.mpr
    have eq := pairMem.mp hp
    rw [partner eq]
    exact eq
  · intros; rfl
  · intro p hp
    exact Prod.ext (partner (pairMem.mp hp)) rfl

private lemma geometric {n o T : ℕ} (eq : n+o^2=4*T) (small : 2*o<n.sqrt)
    {x y : ℕ} (xy : x^2+y^2=T) :
    (n.sqrt<2*x ↔ 4*y^2+((n.sqrt+1)^2-n)≤o^2) ∧ ¬(n.sqrt<2*x ∧ n.sqrt<2*y) := by
  let s := n.sqrt
  have up : n<(s+1)^2 := Nat.lt_succ_sqrt' n
  have summ := Nat.sub_add_cancel (Nat.le_of_lt up)
  have threshold (z : ℕ) : s<2*z ↔ (s+1)^2≤(2*z)^2 := by
    constructor
    · exact fun h => Nat.pow_le_pow_left h _
    · intro h
      by_contra! neg
      exact (not_lt_of_ge h) (Nat.pow_lt_pow_left (by omega) (by decide : 2≠0))
  change (s<2*x ↔ 4*y^2+((s+1)^2-n)≤o^2) ∧ ¬(s<2*x ∧ s<2*y)
  constructor
  · rw [threshold]
    constructor <;> intro h <;> nlinarith
  · rintro ⟨hx,hy⟩
    have h1 := (threshold x).mp hx
    have h2 := (threshold y).mp hy
    have os : o<s+1 := by change 2*o<s at small; omega
    have o2 := Nat.pow_lt_pow_left os (by decide : 2≠0)
    nlinarith

private lemma badCount {n o T : ℕ} (eq : n+o^2=4*T) (small : 2*o<n.sqrt) :
    ((pairs T).filter fun p => n.sqrt<2*p.1).card =
      (exceptionTests o ((n.sqrt+1)^2-n) T).card := by
  let Δ := (n.sqrt+1)^2-n
  refine card_bij' (fun p _ => p.2) (fun b _ => ((T-b^2).sqrt,b)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨ha,too⟩ := mem_filter.mp hp
    have he := pairMem.mp ha
    have bound := (geometric eq small he).1.mp too
    change 4*p.2^2+Δ≤o^2 at bound
    apply mem_filter.mpr
    have square : p.2^2≤(o^2-Δ)/4 := by omega
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr square)),bound,?_⟩
    rw [partner he]
    omega
  · intro b hb
    obtain ⟨_,bound,square⟩ := mem_filter.mp hb
    have bb : b^2≤T := by omega
    have he : (T-b^2).sqrt^2+b^2=T := by omega
    exact mem_filter.mpr ⟨pairMem.mpr he,(geometric eq small he).1.mpr bound⟩
  · intro p hp
    exact Prod.ext (partner (pairMem.mp (mem_filter.mp hp).1)) rfl
  · intros; rfl

private lemma corrected {n o T : ℕ} (eq : n+o^2=4*T) (small : 2*o<n.sqrt) :
    (allTests T).card = ((pairs T).filter fun p => 2*p.1≤n.sqrt ∧ 2*p.2≤n.sqrt).card +
      2*(exceptionTests o ((n.sqrt+1)^2-n) T).card := by
  let s := n.sqrt
  let B := (pairs T).filter fun p => 2*p.1 ≤ s ∧ 2*p.2 ≤ s
  let X := (pairs T).filter fun p => s<2*p.1
  let Y := (pairs T).filter fun p => s<2*p.2
  have swap : X.card=Y.card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hh,hl⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨pairMem.mpr (by simpa [Nat.add_comm] using pairMem.mp hh),hl⟩
    · intro p hp
      obtain ⟨hh,hl⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨pairMem.mpr (by simpa [Nat.add_comm] using pairMem.mp hh),hl⟩
    · intros; rfl
    · intros; rfl
  have bx : Disjoint B X := by
    apply Finset.disjoint_left.mpr
    intro p hb hx
    exact not_lt_of_ge (mem_filter.mp hb).2.1 (mem_filter.mp hx).2
  have byy : Disjoint B Y := by
    apply Finset.disjoint_left.mpr
    intro p hb hy
    exact not_lt_of_ge (mem_filter.mp hb).2.2 (mem_filter.mp hy).2
  have xy : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro p hx hy
    obtain ⟨hh,h1⟩ := mem_filter.mp hx
    exact (geometric eq small (pairMem.mp hh)).2 ⟨h1,(mem_filter.mp hy).2⟩
  have union : pairs T=(B∪X)∪Y := by
    ext p
    by_cases hmem : p∈pairs T
    · simp [B,X,Y,hmem]
      omega
    · simp [B,X,Y,hmem]
  have total := congrArg Finset.card union
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨byy,xy⟩),card_union_of_disjoint bx] at total
  have one : X.card=(exceptionTests o ((n.sqrt+1)^2-n) T).card := badCount eq small
  change (allTests T).card = B.card+2*_
  rw [fullCount]
  omega

end BoundedTwoSquares

theorem OMA.solution : OMA.R_oeis_a393168_R1_H1_R1_H2_R1.H2 := by
  intro n j mod4 small
  let s := n.sqrt
  let o := 2*j+1
  let T := (n+1)/4+j*(j+1)
  let Δ := (s+1)^2-n
  let E := BoundedTwoSquares.exceptionTests o Δ T
  let R := BoundedTwoSquares.allTests T
  let B := (BoundedTwoSquares.pairs T).filter fun p => 2*p.1 ≤ s ∧ 2*p.2 ≤ s
  have exactT : n+o^2=4*T := by
    have parity : n+1=4*((n+1)/4) := by omega
    dsimp [o,T]
    nlinarith
  have correction : R.card=B.card+2*E.card := BoundedTwoSquares.corrected exactT small
  refine ⟨exactT,fun x y he => BoundedTwoSquares.geometric exactT small he,
    BoundedTwoSquares.fullCount T,correction,?_⟩
  change (∃ x y : ℕ,2*x ≤ s ∧ 2*y ≤ s ∧ x^2+y^2=T) ↔
    (o^2<Δ ∧ ∀ q ∈ T.primeFactors, q%4=3 → Even (padicValNat q T)) ∨
    (Δ≤o^2 ∧ 2*E.card<R.card)
  have existsBound : (∃ x y : ℕ,2*x ≤ s ∧ 2*y ≤ s ∧ x^2+y^2=T) ↔ 0<B.card := by
    rw [card_pos]
    constructor
    · rintro ⟨x,y,hx,hy,he⟩
      exact ⟨(x,y),mem_filter.mpr ⟨BoundedTwoSquares.pairMem.mpr he,hx,hy⟩⟩
    · rintro ⟨p,hp⟩
      obtain ⟨hh,hx,hy⟩ := mem_filter.mp hp
      exact ⟨p.1,p.2,hx,hy,BoundedTwoSquares.pairMem.mp hh⟩
  constructor
  · intro sol
    by_cases gap : o^2<Δ
    · obtain ⟨x,y,_,_,he⟩ := sol
      exact Or.inl ⟨gap,Nat.eq_sq_add_sq_iff.mp ⟨x,y,he.symm⟩⟩
    · have := existsBound.mp sol
      exact Or.inr ⟨by omega,by omega⟩
  · rintro (⟨gap,valuations⟩|⟨_,cnt⟩)
    · obtain ⟨x,y,he⟩ := Nat.eq_sq_add_sq_iff.mpr valuations
      refine ⟨x,y,?_,?_,he.symm⟩
      · have g := (BoundedTwoSquares.geometric exactT small he.symm).1
        change s<2*x ↔ 4*y^2+Δ≤o^2 at g
        omega
      · have eq : y^2+x^2=T := by omega
        have g := (BoundedTwoSquares.geometric exactT small eq).1
        change s<2*y ↔ 4*x^2+Δ≤o^2 at g
        omega
    · exact existsBound.mpr (by omega)
