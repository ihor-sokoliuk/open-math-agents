import OMAReductions.R_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_R1

-- Credit: @ihor-sokoliuk

/-!
For a contraction f, use the closure of the points sharing their fiber
with another point. This definition is independent of a choice of open
isomorphism locus. On both sides of a flip of fourfolds the dimension of
this closed set is one or two. Termination reduces to the eventual
absence of two-dimensional forward loci and termination of the remaining
one-dimensional forward case.
-/

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open OMA.S_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3
open scoped AlgebraicGeometry

namespace OMA.R_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_R1_H1_R1

/-- A proper closed subset of an integral fourfold which avoids every
codimension-one point and contains a strict specialization. -/
def H1 : Prop :=
  ∀ (X : Scheme.{0}) [IsIntegral X], topologicalKrullDim X = 4 →
    ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ →
      (∀ x ∈ Z, coheight x ≠ 1) → (∃ x ∈ Z, ∃ y ∈ Z, x < y) →
      topologicalKrullDim Z = 1 ∨ topologicalKrullDim Z = 2

/-- In any infinite sequence the forward locus is eventually
one-dimensional. Both dimension bounds are available at every step. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (X : ℕ → TerminalVariety K 4) (W : ℕ → ProjectiveVariety K)
    (f : ∀ i, (X i).V.X ⟶ (W i).X) (g : ∀ i, (X (i+1)).V.X ⟶ (W i).X),
    let D (A : TerminalVariety K 4) (B : ProjectiveVariety K) (p : A.V.X ⟶ B.X) :=
      topologicalKrullDim (closure {x : A.V.X | ∃ y : A.V.X, y ≠ x ∧ p y = p x})
    let side (A : TerminalVariety K 4) (B : ProjectiveVariety K) (p : A.V.X ⟶ B.X) (s : ℤ) :=
      p ≫ B.base = A.V.base ∧ IsProper p ∧ IsSmallBirational p ∧
      RelativePicardOne A.V B p A.canonical ∧ HasRelativeDegreeSign A.V B p A.canonical s
    (∀ i, side (X i) (W i) (f i) (-1) ∧ side (X (i+1)) (W i) (g i) 1 ∧
      (D (X i) (W i) (f i) = 1 ∨ D (X i) (W i) (f i) = 2) ∧
      (D (X (i+1)) (W i) (g i) = 1 ∨ D (X (i+1)) (W i) (g i) = 2)) →
    ∃ N : ℕ, ∀ i ≥ N, D (X i) (W i) (f i) = 1

/-- Termination when every forward locus is one-dimensional. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (X : ℕ → TerminalVariety K 4) (W : ℕ → ProjectiveVariety K)
    (f : ∀ i, (X i).V.X ⟶ (W i).X) (g : ∀ i, (X (i+1)).V.X ⟶ (W i).X),
    let D (A : TerminalVariety K 4) (B : ProjectiveVariety K) (p : A.V.X ⟶ B.X) :=
      topologicalKrullDim (closure {x : A.V.X | ∃ y : A.V.X, y ≠ x ∧ p y = p x})
    let side (A : TerminalVariety K 4) (B : ProjectiveVariety K) (p : A.V.X ⟶ B.X) (s : ℤ) :=
      p ≫ B.base = A.V.base ∧ IsProper p ∧ IsSmallBirational p ∧
      RelativePicardOne A.V B p A.canonical ∧ HasRelativeDegreeSign A.V B p A.canonical s
    (∀ i, side (X i) (W i) (f i) (-1) ∧ side (X (i+1)) (W i) (g i) 1 ∧
      D (X i) (W i) (f i) = 1 ∧
      (D (X (i+1)) (W i) (g i) = 1 ∨ D (X (i+1)) (W i) (g i) = 2)) →
    False

/-- The intrinsic closed locus misses the preimage of every open set
on which the restriction is an isomorphism. The restriction argument uses
morphismRestrict_ι as in the parent reduction
reductions/wp-are-infinite-sequences-of-flips-possible-in-dimensions-greater-than-3.R1.lean. -/
theorem locus_subset {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens) (hi : IsIso (f ∣_ U)) :
    closure {x : X | ∃ y : X, y ≠ x ∧ f y = f x} ⊆ (f ⁻¹' (U : Set Y))ᶜ := by
  apply closure_minimal _ (U.isOpen.preimage f.continuous).isClosed_compl
  rintro x ⟨y,hy,eq⟩ hx
  change f x ∈ U at hx
  have inj := (f ∣_ U).homeomorph.injective
  let x' : (f ⁻¹ᵁ U : Scheme) := ⟨x,hx⟩
  let y' : (f ⁻¹ᵁ U : Scheme) := ⟨y,by change f y ∈ U; rwa [eq]⟩
  have val (p : (f ⁻¹ᵁ U : Scheme)) : U.ι ((f ∣_ U) p) = f p.val := by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    rfl
  have e : y' = x' := by
    apply inj
    apply Subtype.ext
    change U.ι ((f ∣_ U) y') = U.ι ((f ∣_ U) x')
    rw [val,val]
    exact eq
  exact hy (congrArg Subtype.val e)

/-- A nonconstant integral contracted curve maps into the locus, with
a strict specialization from the image of its generic point. -/
theorem curve_pair {K : Type} [Field K] {V W : ProjectiveVariety K} {f : V.X ⟶ W.X}
    {C : Scheme} [IsIntegral C] {c : C ⟶ FieldSpec K} {g : C ⟶ V.X}
    (hc : IsContractedCurve V W f c g) :
    let Z := closure {x : V.X | ∃ y : V.X, y ≠ x ∧ f y = f x}
    (∀ z : C, g z ∈ Z) ∧ ∃ z : C, g z < g (genericPoint C) := by
  intro Z
  obtain ⟨x,y,hxy⟩ := hc.2.2.2.2.1
  obtain ⟨p,_,he⟩ := hc.2.2.2.2.2
  have point : Subsingleton (PrimeSpectrum K) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
  have fiber (u v : C) : f (g u) = f (g v) := by
    have same : c u = c v := @Subsingleton.elim (PrimeSpectrum K) point _ _
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, he,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,same]
  constructor
  · intro z
    apply subset_closure
    by_cases h : g x = g z
    · exact ⟨g y,fun e => hxy (h.trans e.symm),fiber y z⟩
    · exact ⟨g x,h,fiber x z⟩
  · obtain ⟨z,hz⟩ : ∃ z, g z ≠ g (genericPoint C) := by
      by_contra! h
      exact hxy ((h x).trans (h y).symm)
    have h := (genericPoint_specializes z).map g.continuous
    exact ⟨z,lt_of_le_not_ge (Scheme.le_iff_specializes.mpr h) fun h' =>
      hz ((Scheme.le_iff_specializes.mp h').antisymm h).eq⟩

/-- Each contraction in the flip diagram has locus of dimension one or two. -/
theorem locus_dimension (dim : H1) {K : Type} [Field K] (A : TerminalVariety K 4)
    (W : ProjectiveVariety K) (f : A.V.X ⟶ W.X) (hs : IsSmallBirational f)
    (hr : RelativePicardOne A.V W f A.canonical) :
    let d := topologicalKrullDim (closure {x : A.V.X | ∃ y : A.V.X, y ≠ x ∧ f y = f x})
    d = 1 ∨ d = 2 := by
  have : IsIntegral A.V.X := A.V.integral
  have : IsIntegral W.X := W.integral
  obtain ⟨U,hU,hi,_,hu⟩ := hs
  have sub := locus_subset f U hi
  apply dim A.V.X A.dimension _ isClosed_closure
  · intro h
    obtain ⟨y,hy⟩ := hU.nonempty
    let z : (f ⁻¹ᵁ U : Scheme) := (f ∣_ U).homeomorph.symm ⟨y,hy⟩
    exact sub (h.symm ▸ Set.mem_univ z.val) z.property
  · exact fun x hx hx1 => sub hx (hu x hx1)
  · obtain ⟨C,hc,_,c,g,_,curve,_,_⟩ := hr.1
    obtain ⟨inside,z,hlt⟩ := curve_pair curve
    exact ⟨g z,inside z,g (genericPoint C),inside _,hlt⟩

theorem main : H1 → H2 → H3 → OMA.R_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_R1.H1 := by
  intro dim surfaces curves K _ _ _ X flips _ _
  choose W f g h using flips
  obtain ⟨N,tail⟩ := surfaces K X W f g (by
    intro i
    obtain ⟨ef,eg,pf,pg,sf,sg,rf,rg,df,dg⟩ := h i
    exact ⟨⟨ef,pf,sf,rf,df⟩,⟨eg,pg,sg,rg,dg⟩,
      locus_dimension dim _ _ _ sf rf,locus_dimension dim _ _ _ sg rg⟩)
  refine curves K (fun i => X (N+i)) (fun i => W (N+i))
    (fun i => f (N+i)) (fun i => g (N+i)) ?_
  intro i
  obtain ⟨ef,eg,pf,pg,sf,sg,rf,rg,df,dg⟩ := h (N+i)
  exact ⟨⟨ef,pf,sf,rf,df⟩,⟨eg,pg,sg,rg,dg⟩,tail (N+i) (Nat.le_add_right N i),
    locus_dimension dim _ _ _ sg rg⟩

end OMA.R_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_R1_H1_R1
