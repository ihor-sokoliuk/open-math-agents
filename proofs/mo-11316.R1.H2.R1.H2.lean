import OMAReductions.R_mo_11316_R1_H2_R1

/-!
# Integral extension and smooth reduction of local points

Credit: @ihor-sokoliuk
-/

open AlgebraicGeometry CategoryTheory

namespace IntegralPoints

lemma extension (X : Scheme) (f : X ⟶ Spec (CommRingCat.of ℤ)) (hf : IsProper f)
    (R K : Type) [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    Function.Bijective (fun y : Spec (CommRingCat.of R) ⟶ X =>
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ y) := by
  have hv : ValuativeCriterion f := by
    rw [IsProper.eq_valuativeCriterion] at hf
    exact hf.1.1.1
  let square := fun x : Spec (CommRingCat.of K) ⟶ X =>
    (show ValuativeCommSq f from
      { R := R
        K := K
        i₁ := x
        i₂ := specZIsTerminal.from _
        commSq := ⟨specZIsTerminal.hom_ext _ _⟩ })
  constructor
  · intro y z he
    let s := square (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ z)
    let a : s.commSq.LiftStruct := ⟨y, he, specZIsTerminal.hom_ext _ _⟩
    let b : s.commSq.LiftStruct := ⟨z, rfl, specZIsTerminal.hom_ext _ _⟩
    exact congrArg (fun t : s.commSq.LiftStruct => t.l) ((hv.uniqueness s).elim a b)
  · intro x
    obtain ⟨u⟩ := hv (square x)
    exact ⟨u.default.l, u.default.fac_left⟩

lemma ring_lift (A : Type) [CommRing A] [Algebra.Smooth ℤ A]
    (p : ℕ) [Fact p.Prime] (x : A →+* ZMod p) :
    ∃ y : A →+* ℤ_[p], PadicInt.toZMod.comp y = x := by
  let I := IsLocalRing.maximalIdeal ℤ_[p]
  let e : IsLocalRing.ResidueField ℤ_[p] ≃+* ZMod p := PadicInt.residueField
  let q : A →ₐ[ℤ] ℤ_[p] ⧸ I := (e.symm.toRingHom.comp x).toIntAlgHom
  obtain ⟨y, hy⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete q
  refine ⟨y.toRingHom, ?_⟩
  ext a
  rw [PadicInt.toZMod_eq_residueField_comp_residue]
  have ha : IsLocalRing.residue ℤ_[p] (y a) = e.symm (x a) := AlgHom.congr_fun hy a
  change e (IsLocalRing.residue ℤ_[p] (y a)) = x a
  exact (congrArg e ha).trans (e.apply_symm_apply _)

lemma chart (X : Scheme) (K : Type) [Field K] (x : Spec (CommRingCat.of K) ⟶ X) :
    ∃ (A : CommRingCat) (i : Spec A ⟶ X), IsOpenImmersion i ∧
      ∃ y : Spec (CommRingCat.of K) ⟶ Spec A, y ≫ i = x := by
  let z := x (IsLocalRing.closedPoint K)
  let i := X.affineOpenCover.f (X.affineOpenCover.idx z)
  have hi : IsOpenImmersion i := X.affineOpenCover.map_prop _
  have h : Set.range x ⊆ i.opensRange := by
    rintro _ ⟨t, rfl⟩
    obtain rfl := Subsingleton.elim t (IsLocalRing.closedPoint K)
    exact X.affineOpenCover.covers z
  exact ⟨_, i, inferInstance, IsOpenImmersion.lift i x h, IsOpenImmersion.lift_fac i x h⟩

lemma smooth_chart (X : Scheme) (f : X ⟶ Spec (CommRingCat.of ℤ)) (hf : Smooth f)
    (A : CommRingCat) (i : Spec A ⟶ X) (hi : IsOpenImmersion i) :
    Algebra.Smooth ℤ A := by
  have h : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℤ A))) := by
    rw [specZIsTerminal.hom_ext (Spec.map (CommRingCat.ofHom (algebraMap ℤ A))) (i ≫ f)]
    infer_instance
  have hA : (algebraMap ℤ A).Smooth :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp h
  exact RingHom.smooth_algebraMap.mp hA

lemma reduction (X : Scheme) (f : X ⟶ Spec (CommRingCat.of ℤ)) (hf : Smooth f)
    (p : ℕ) [Fact p.Prime] :
    Function.Surjective (fun y : Spec (CommRingCat.of ℤ_[p]) ⟶ X =>
      Spec.map (CommRingCat.ofHom (PadicInt.toZMod (p := p))) ≫ y) := by
  intro x
  obtain ⟨A, i, hi, y, rfl⟩ := chart X (ZMod p) x
  have : Algebra.Smooth ℤ A := smooth_chart X f hf A i hi
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  obtain ⟨ψ, hψ⟩ := ring_lift A p φ.hom
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ i, ?_⟩
  have hcomp : CommRingCat.ofHom ψ ≫ CommRingCat.ofHom (PadicInt.toZMod (p := p)) = φ :=
    CommRingCat.hom_ext hψ
  dsimp only
  rw [← Category.assoc, ← Spec.map_comp, hcomp]

/-- One finite family of smooth rings tests all fields simultaneously.
In particular, the chart selected for a point may depend on the prime. -/
lemma finite_charts (X : Scheme) (f : X ⟶ Spec (CommRingCat.of ℤ))
    (hs : Smooth f) (hp : IsProper f) :
    ∃ (I : Type) (_ : Fintype I) (A : I → CommRingCat) (j : ∀ i, Spec (A i) ⟶ X),
      (∀ i, IsOpenImmersion (j i) ∧ Algebra.Smooth ℤ (A i)) ∧
      (∀ z : X, ∃ i, z ∈ Set.range (j i)) ∧
      ∀ (K : Type) [Field K], Nonempty (Spec (CommRingCat.of K) ⟶ X) ↔
        ∃ i, Nonempty (A i →+* K) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let U := X.affineOpenCover
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover
    (fun z : X => Set.range (U.f (U.idx z)))
    (fun z => (IsOpenImmersion.isOpen_range (U.f (U.idx z))).mem_nhds (U.covers z))
  let A := fun i : ↥t => U.X (U.idx i.val)
  let j := fun i : ↥t => U.f (U.idx i.val)
  have hj (i : ↥t) : IsOpenImmersion (j i) := U.map_prop _
  have hc (z : X) : ∃ i, z ∈ Set.range (j i) := by
    have hz : z ∈ (⊤ : Set X) := trivial
    rw [← ht, Set.mem_iUnion] at hz
    obtain ⟨w, _, ⟨hw, rfl⟩, h⟩ := hz
    exact ⟨⟨w, hw⟩, h⟩
  refine ⟨↥t, inferInstance, A, j, fun i => ⟨hj i, smooth_chart X f hs _ _ (hj i)⟩, hc, ?_⟩
  intro K hK
  constructor
  · rintro ⟨x⟩
    obtain ⟨i, hi⟩ := hc (x (IsLocalRing.closedPoint K))
    have him := hj i
    have hr : Set.range x ⊆ (j i).opensRange := by
      rintro _ ⟨v, rfl⟩
      obtain rfl := Subsingleton.elim v (IsLocalRing.closedPoint K)
      exact hi
    exact ⟨i, ⟨(Spec.preimage (IsOpenImmersion.lift (j i) x hr)).hom⟩⟩
  · rintro ⟨i, ⟨u⟩⟩
    exact ⟨Spec.map (CommRingCat.ofHom u) ≫ j i⟩

theorem places : OMA.R_mo_11316_R1_H2_R1.H2 := by
  intro X f p hp
  exact ⟨fun hf => extension X f hf ℤ_[p] ℚ_[p], fun hs => reduction X f hs p⟩

theorem equivalence : OMA.R_mo_11316_R1_H2_R1.H1 ↔ OMA.R_mo_11316_R1.H2 :=
  OMA.R_mo_11316_R1_H2_R1.finite_tests_iff places

end IntegralPoints

theorem OMA.solution : OMA.R_mo_11316_R1_H2_R1.H2 := IntegralPoints.places

