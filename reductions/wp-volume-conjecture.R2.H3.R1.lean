import OMAReductions.R_wp_volume_conjecture_R2

-- Credit: @ihor-sokoliuk
/-!
# Finite tests for the upper growth bound

Test only finitely many real three-chains at a time. The coordinates may
depend on both the tests and the color, with additive error on the equations
and the exponential objective. Passing to a frequently attained threshold
before taking the compact intersection avoids any uniformity in the tests.
-/

namespace OMA.R_wp_volume_conjecture_R2_H3_R1

open OMA.S_wp_volume_conjecture CategoryTheory Filter Set
open scoped Topology Classical

noncomputable section

theorem continuous_eval {ι : Type} (z : ι →₀ ℝ) :
    Continuous (fun x : ι → ℝ => Finsupp.linearCombination ℝ x z) := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

/-- Approximate finite feasibility for continuous inequalities on a cube. -/
def H1 : Prop :=
  ∀ (ι κ : Type) (f : κ → (ι → ℝ) → ℝ) (o : (ι → ℝ) → ℝ),
    (∀ k, Continuous (f k)) → Continuous o →
    (∀ T : Finset κ, ∀ ε : ℝ, 0 < ε →
      ∃ x : ι → ℝ, (∀ i, |x i| ≤ 1) ∧ (∀ k ∈ T, f k x ≤ ε) ∧ o x ≤ ε) →
    ∃ x : ι → ℝ, (∀ i, |x i| ≤ 1) ∧ (∀ k, f k x ≤ 0) ∧ o x ≤ 0

/-- For each fixed family of tests, only coordinates occurring in the tests
or the chosen fundamental cycle are available. The cutoff may depend on the
family and the error tolerance. -/
def H2 : Prop := ∀ (strands : ℕ) (word : Word), 0 < strands →
    (∀ crossing ∈ word, crossing.1 + 1 < strands) →
    ∀ tube : TubeDomain → Sphere, Topology.IsOpenEmbedding tube →
      coreImage tube = braidClosure strands word →
    let X := TopCat.of (Exterior tube)
    ∀ z : SingularChains ℤ X 3, IsFundamental (exteriorBoundary tube) z →
    ∀ J : ℕ → Laurent, (∀ n, IsReducedJones strands word (n + 2) (J n)) →
    let Z : SingularChains ℝ X 3 := z.mapRange (fun a : ℤ => (a : ℝ)) (by simp)
    ∀ T : Finset (SingularChains ℝ X 3),
      (∀ c ∈ T, (∃ σ : Simplex 4 ⟶ X, c = chainBoundary (n := 3) (Finsupp.single σ 1)) ∨
        (∃ σ : Simplex 3 ⟶ X, range σ ⊆ exteriorBoundary tube ∧ c = Finsupp.single σ 1)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ x : SingularChains ℝ X 3,
      x.support ⊆ Z.support ∪ T.biUnion (fun c => c.support) ∧ (∀ σ, |x σ| ≤ 1) ∧
      (∀ c ∈ T, |c.sum (fun σ a => a * x σ)| ≤ ε) ∧
      jonesGrowth (J n) (n + 2) ≤ Real.exp (regularIdealTetrahedronVolume *
        Z.sum (fun σ a => a * x σ) / (2 * Real.pi)) + ε

theorem main : H1 → H2 → OMA.R_wp_volume_conjecture_R2.H3 := by
  intro compact finite strands word hs hw tube ht hc X z hz J hJ r hr
  let Z : SingularChains ℝ X 3 := z.mapRange (fun a : ℤ => (a : ℝ)) (by simp)
  let good : SingularChains ℝ X 3 → Prop := fun c =>
    (∃ σ : Simplex 4 ⟶ X, c = chainBoundary (n := 3) (Finsupp.single σ 1)) ∨
    (∃ σ : Simplex 3 ⟶ X, range σ ⊆ exteriorBoundary tube ∧ c = Finsupp.single σ 1)
  let κ := {c // good c}
  let f := fun (c : κ) (x : (Simplex 3 ⟶ X) → ℝ) => |Finsupp.linearCombination ℝ x c.val|
  let o := fun x : (Simplex 3 ⟶ X) → ℝ =>
    r - Real.exp (regularIdealTetrahedronVolume * Finsupp.linearCombination ℝ x Z /
      (2 * Real.pi))
  have ho : Continuous o :=
    continuous_const.sub (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_eval Z)).div_const _))
  have approx (s : Finset κ) (ε : ℝ) (hε : 0 < ε) :
      ∃ x : (Simplex 3 ⟶ X) → ℝ, (∀ i, |x i| ≤ 1) ∧ (∀ k ∈ s, f k x ≤ ε) ∧ o x ≤ ε := by
    let T := s.image (fun c => c.val)
    have hT : ∀ c ∈ T, good c := by
      intro c h
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp h
      exact d.property
    have late := finite strands word hs hw tube ht hc z hz J hJ T hT ε hε
    obtain ⟨n, hn, x, -, hx, he, hobj⟩ := (hr.and_eventually late).exists
    refine ⟨x, hx, ?_, ?_⟩
    · intro k hk
      simpa only [f, Finsupp.linearCombination_apply, smul_eq_mul] using
        he k.val (Finset.mem_image_of_mem _ hk)
    · simp only [o, Finsupp.linearCombination_apply, smul_eq_mul]
      exact sub_le_iff_le_add'.mpr (hn.trans hobj)
  obtain ⟨x, hx, hf, hobj⟩ := compact _ κ f o (fun c => (continuous_eval c.val).abs) ho approx
  refine ⟨Finsupp.linearCombination ℝ x, ?_, ?_, ?_, sub_nonpos.mp hobj⟩
  · intro σ
    simpa using hx σ
  · intro σ
    exact abs_nonpos_iff.mp (hf ⟨_, Or.inl ⟨σ, rfl⟩⟩)
  · intro σ hσ
    exact abs_nonpos_iff.mp (hf ⟨_, Or.inr ⟨σ, hσ, rfl⟩⟩)

end

end OMA.R_wp_volume_conjecture_R2_H3_R1
