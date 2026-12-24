import OMAReductions.R_arxiv_2407_01164_R1_H2_R2
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

-- Credit: @ihor-sokoliuk

/-! # A finite basis for word equations in a linear group

The coordinate ring has two independent generic matrices per generator.
Only at evaluation do we pair a group element with its inverse. -/

open FirstOrder FirstOrder.Language OMA.S_arxiv_2407_01164

namespace OMA.LinearEquations

/-- Over finitely many variables, keep a finite set of whole blocks of
polynomial equations. Each generator of the ideal comes from one block. -/
lemma finite_blocks {σ I J K : Type} [Finite σ] [Field K]
    (P : I → J → MvPolynomial σ K) :
    ∃ S : Finset I, ∀ y : σ → K,
      (∀ i ∈ S, ∀ j, MvPolynomial.eval y (P i j) = 0) →
      ∀ i j, MvPolynomial.eval y (P i j) = 0 := by
  classical
  let p := fun ij : I × J => P ij.1 ij.2
  obtain ⟨T, hT, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial σ K) (Set.range p)).mp
      (IsNoetherian.noetherian _)
  have covered : ∀ z : T, ∃ ij, p ij = z.val := fun z => hT z.property
  choose e he using covered
  refine ⟨Finset.univ.image (fun z : T => (e z).1), fun y hy i j => ?_⟩
  have hs : Ideal.span (Set.range p) ≤ RingHom.ker (MvPolynomial.eval y) := by
    change Ideal.span (Set.range p) = Ideal.span (↑T : Set (MvPolynomial σ K)) at hspan
    rw [hspan, Ideal.span_le]
    intro q hq
    let z : T := ⟨q, hq⟩
    have hz : p (e z) = q := he z
    rw [← hz]
    apply RingHom.mem_ker.mpr
    exact hy (e z).1 (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩) (e z).2
  have hm : p (i,j) ∈ Ideal.span (Set.range p) := Ideal.subset_span ⟨(i,j), rfl⟩
  exact RingHom.mem_ker.mp (hs hm)

/-- Realize the matrix of a term and of its inverse by two polynomial
matrices. At a product the second matrices must multiply in reverse order. -/
lemma matrices {α W K : Type} [Group W] [Field K] {d : ℕ}
    (ρ : W →* Matrix (Fin d) (Fin d) K) :
    let _ := groupStructure W
    let σ := α × Bool × Fin d × Fin d
    let v := fun (y : α → W) (a : σ) =>
      ρ (if a.2.1 then (y a.1)⁻¹ else y a.1) a.2.2.1 a.2.2.2
    ∀ t : groupLanguage.Term α, ∃ A B : Matrix (Fin d) (Fin d) (MvPolynomial σ K),
      ∀ y : α → W, (MvPolynomial.eval (v y)).mapMatrix A = ρ (t.realize y) ∧
        (MvPolynomial.eval (v y)).mapMatrix B = ρ ((t.realize y)⁻¹) := by
  intro instW σ v t
  induction t with
  | var a =>
    let M := fun b : Bool => Matrix.of (fun i j : Fin d =>
      (MvPolynomial.X (a,b,i,j) : MvPolynomial σ K))
    refine ⟨M false, M true, fun y => ?_⟩
    constructor <;> ext i j <;> simp [M, v]
  | @func n f ts ih =>
    change GroupSymbol n at f
    cases f with
    | one =>
      refine ⟨1, 1, fun y => ?_⟩
      change _ = ρ 1 ∧ _ = ρ ((1 : W)⁻¹)
      simp
    | inv =>
      obtain ⟨A, B, h⟩ := ih 0
      refine ⟨B, A, fun y => ⟨(h y).2, ?_⟩⟩
      change (MvPolynomial.eval (v y)).mapMatrix A = ρ ((((ts 0).realize y)⁻¹)⁻¹)
      rw [inv_inv]
      exact (h y).1
    | mul =>
      obtain ⟨A, B, h⟩ := ih 0
      obtain ⟨C, D, k⟩ := ih 1
      refine ⟨A * C, D * B, fun y => ?_⟩
      change _ = ρ ((ts 0).realize y * (ts 1).realize y) ∧
        _ = ρ (((ts 0).realize y * (ts 1).realize y)⁻¹)
      rw [map_mul, map_mul, map_mul, mul_inv_rev, map_mul,
        (h y).1, (h y).2, (k y).1, (k y).2]
      exact ⟨rfl, rfl⟩

end OMA.LinearEquations

open OMA.LinearEquations

theorem OMA.solution : OMA.R_arxiv_2407_01164_R1_H2_R2.H1 := by
  classical
  intro W _ d K _ ρ hinj instW α ι _ z
  let σ := α × Bool × Fin d × Fin d
  let v := fun (y : α → W) (a : σ) =>
    ρ (if a.2.1 then (y a.1)⁻¹ else y a.1) a.2.2.1 a.2.2.2
  choose A B h using matrices (α := α) ρ
  let P := fun i (ij : Fin d × Fin d) =>
    A (z i).1 ij.1 ij.2 - A (z i).2 ij.1 ij.2
  have test : ∀ (y : α → W) (i : ι),
      (∀ ij, MvPolynomial.eval (v y) (P i ij) = 0) ↔
      (z i).1.realize y = (z i).2.realize y := by
    intro y i
    have coord (t : groupLanguage.Term α) (a b : Fin d) :
        MvPolynomial.eval (v y) (A t a b) = ρ (t.realize y) a b :=
      congrArg (fun M : Matrix (Fin d) (Fin d) K => M a b) (h t y).1
    simp only [P, map_sub, coord, sub_eq_zero]
    constructor
    · intro he
      apply hinj
      ext a b
      exact he (a,b)
    · intro he
      rw [he]
      intro ij
      rfl
  obtain ⟨S, hS⟩ := finite_blocks P
  exact ⟨S, fun y hy i => (test y i).mp
    (hS (v y) (fun j hj => (test y j).mpr (hy j hj)) i)⟩
