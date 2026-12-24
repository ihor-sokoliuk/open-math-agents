import OMAReductions.R_arxiv_1911_08213_R1
import Mathlib

/-!
# Spherical pages of singular initial forms

Credit: @ihor-sokoliuk

For a homogeneous form h, its positive page consists of unit vectors on
which h has strictly positive real value. The norm is that of the given
ambient space. Passing from the affine fiber to this page and back is
unconditional. Comparing the two pages under embedded equivalence of
the original germs remains open.
-/

namespace OMA.R_arxiv_1911_08213_R1_H2_R1

open OMA.S_arxiv_1911_08213

/-- Compare the positive pages on the same ambient unit sphere. -/
def H1 : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (f g : Ambient d → ℂ)
    (p q : FormalMultilinearSeries ℂ (Ambient d) ℂ) (m n : ℕ),
    2 ≤ m → m ≤ n → f 0 = 0 → g 0 = 0 →
    ReducedAtOrigin f → ReducedAtOrigin g →
    HasInitialTerm f p m → HasInitialTerm g q n → EmbeddedEquivalent f g →
    Nonempty (ContinuousMap.HomotopyEquiv
      {z : Ambient d // ‖z‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧ p m (fun _ ↦ z) = (r : ℂ)}
      {z : Ambient d // ‖z‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧ q n (fun _ ↦ z) = (r : ℂ)})

/-- A radial homeomorphism for any positive-degree form. Homogeneity only
along nonnegative real scalars is required. Both directions are prescribed. -/
def H2 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (h : E → ℂ) (m : ℕ),
    0 < m → Continuous h →
    (∀ (t : ℝ), 0 ≤ t → ∀ x : E, h ((t : ℂ) • x) = (t : ℂ) ^ m * h x) →
    ∃ e : {x : E // h x = 1} ≃ₜ
        {x : E // ‖x‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧ h x = (r : ℂ)},
      (∀ x, (e x).1 = ((‖x.1‖⁻¹ : ℝ) : ℂ) • x.1) ∧
      (∀ y, (e.symm y).1 = (((‖h y.1‖ ^ ((m : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) • y.1)

/-- The comparison applies to any positive-degree diagonal multilinear
form, independently of whether it is an initial term. -/
lemma diagonal {d m : ℕ} (radial : H2) (hm : 0 < m)
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin m ↦ Ambient d) ℂ) :
    Nonempty ({z : Ambient d // L (fun _ ↦ z) = 1} ≃ₜ
      {z : Ambient d // ‖z‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧ L (fun _ ↦ z) = (r : ℂ)}) := by
  have hc : Continuous (fun z : Ambient d ↦ L (fun _ ↦ z)) :=
    L.cont.comp (continuous_pi fun _ ↦ continuous_id)
  have hs (t : ℝ) (_ : 0 ≤ t) (z : Ambient d) :
      L (fun _ ↦ (t : ℂ) • z) = (t : ℂ) ^ m * L (fun _ ↦ z) := by
    simpa using L.map_smul_univ (fun _ ↦ (t : ℂ)) (fun _ ↦ z)
  obtain ⟨e, _, _⟩ := radial (fun z ↦ L (fun _ ↦ z)) m hm hc hs
  exact ⟨e⟩

/-- In either direction the homotopy comparison transports along the two
radial homeomorphisms. -/
lemma comparison_iff {X Y U V : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] [TopologicalSpace V]
    (e : X ≃ₜ U) (f : Y ≃ₜ V) :
    Nonempty (ContinuousMap.HomotopyEquiv X Y) ↔
    Nonempty (ContinuousMap.HomotopyEquiv U V) := by
  constructor
  · rintro ⟨h⟩
    exact ⟨(e.symm.toHomotopyEquiv.trans h).trans f.toHomotopyEquiv⟩
  · rintro ⟨h⟩
    exact ⟨(e.toHomotopyEquiv.trans h).trans f.symm.toHomotopyEquiv⟩

theorem main : H1 → H2 → OMA.R_arxiv_1911_08213_R1.H2 := by
  intro pages radial d hd f g p q m n hm hmn hf hg rf rg hp hq eq
  obtain ⟨ep⟩ := diagonal radial hp.1 (p m)
  obtain ⟨eq'⟩ := diagonal radial hq.1 (q n)
  exact (comparison_iff ep eq').mpr (pages d hd f g p q m n hm hmn hf hg rf rg hp hq eq)

end OMA.R_arxiv_1911_08213_R1_H2_R1

