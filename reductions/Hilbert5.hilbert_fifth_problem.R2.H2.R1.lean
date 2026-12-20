import OMAReductions.R_Hilbert5_hilbert_fifth_problem_R2

/-!
# A maximal section in a tower of Lie quotients

Use Brouwer's theorem twice. Local sections bound all quotient dimensions from above.
A section at maximal dimension remains injective after projection to every finer quotient.
Its projected image is therefore a neighborhood, isolating the identity in the image
of the coarse kernel. Local connectedness then gives a single neighborhood that works
for every refinement. A sufficiently fine quotient is an isomorphism.

Classical inputs include Gleason–Yamabe, the local cross section theorem
(K. Nagami, Cross sections in locally compact groups, 1963), and invariance of domain.
-/

-- Credit: @ihor-sokoliuk

open Set Topology Filter

namespace OMA.R_Hilbert5_hilbert_fifth_problem_R2_H2_R1

/-- Sequential Lie approximation for a connected locally Euclidean group.
No dimension estimate, inverse limit identification, or section is required here. -/
def H1 : Prop := ∀ (n : ℕ), 2 ≤ n → ∀ (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G],
    ∃ (K : ℕ → Subgroup G) (d : ℕ → ℕ), Antitone K ∧
      (∀ W ∈ 𝓝 (1 : G), ∃ i, (K i : Set G) ⊆ W) ∧
      ∀ i, ∃ (L : Type) (_ : Group L) (_ : TopologicalSpace L)
        (_ : IsTopologicalGroup L) (_ : T2Space L) (f : G →* L),
        Continuous f ∧ IsOpenMap f ∧ Function.Surjective f ∧ f.ker = K i ∧
        Nonempty (LieGroupPresentation L (d i))

/-- Local cross sections for open quotient maps out of a connected manifold group. -/
def H2 : Prop := ∀ (n : ℕ) (G L : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L] (f : G →* L),
    Continuous f → IsOpenMap f → Function.Surjective f →
    ∃ (U : Set L) (s : L → G), IsOpen U ∧ 1 ∈ U ∧ ContinuousOn s U ∧
      s 1 = 1 ∧ ∀ y ∈ U, f (s y) = y

/-- The dimension bound and local openness in Brouwer's invariance of domain theorem. -/
def H3 : Prop := ∀ (a b : ℕ) (U : Set (EuclideanSpace ℝ (Fin a))) (x : EuclideanSpace ℝ (Fin a))
    (f : EuclideanSpace ℝ (Fin a) → EuclideanSpace ℝ (Fin b)),
    U ∈ 𝓝 x → ContinuousOn f U → InjOn f U → a ≤ b ∧ (a = b → f '' U ∈ 𝓝 (f x))

/-- Uniform control of the coarse kernel by all refinements in which a fixed section
has neighborhood image. Only the source needs local connectedness. -/
def H4 : Prop := ∀ (G L : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyConnectedSpace G] [Group L] [TopologicalSpace L] (f : G →* L)
    (U : Set L) (s : L → G), Continuous f → IsOpen U → 1 ∈ U → ContinuousOn s U →
    s 1 = 1 → (∀ y ∈ U, f (s y) = y) →
    ∃ V ∈ 𝓝 (1 : G), ∀ (M : Type) [Group M] [TopologicalSpace M] [T2Space M]
      (g : G →* M), Continuous g → g.ker ≤ f.ker → (g ∘ s) '' U ∈ 𝓝 (1 : M) →
      ∀ x ∈ V, f x = 1 → g x = 1

/-- Conjugate a local injection by two charts and pull the neighborhood back. -/
theorem chart_injection (h : H3) (a b : ℕ) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin a)) X]
    [ChartedSpace (EuclideanSpace ℝ (Fin b)) Y] {U : Set X} {x : X} {f : X → Y}
    (hu : U ∈ 𝓝 x) (hc : ContinuousOn f U) (hi : InjOn f U) :
    a ≤ b ∧ (a = b → f '' U ∈ 𝓝 (f x)) := by
  let e := chartAt (EuclideanSpace ℝ (Fin a)) x
  let p := chartAt (EuclideanSpace ℝ (Fin b)) (f x)
  have he : x ∈ e.source := mem_chart_source _ _
  have hp : f x ∈ p.source := mem_chart_source _ _
  let A := U ∩ f ⁻¹' p.source
  have ha : A ∈ 𝓝 x :=
    inter_mem hu ((hc.continuousAt hu).preimage_mem_nhds (p.open_source.mem_nhds hp))
  let B := e.target ∩ e.symm ⁻¹' A
  have hb : B ∈ 𝓝 (e x) := by
    refine inter_mem (e.open_target.mem_nhds (e.map_source he)) ?_
    apply (e.continuousAt_symm (e.map_source he)).preimage_mem_nhds
    rwa [e.left_inv he]
  have hβ : B ⊆ e.target := inter_subset_left
  have hU : MapsTo e.symm B U := fun _ hz => hz.2.1
  have hP : MapsTo (f ∘ e.symm) B p.source := fun _ hz => hz.2.2
  have hcont := p.continuousOn_toFun.comp
    (hc.comp (e.continuousOn_invFun.mono hβ) hU) hP
  have hinj : InjOn (p ∘ f ∘ e.symm) B := by
    intro y hy z hz hyz
    exact e.symm.injOn hy.1 hz.1 (hi (hU hy) (hU hz) (p.injOn (hP hy) (hP hz) hyz))
  obtain ⟨hle, hopen⟩ := h a b B (e x) _ hb hcont hinj
  refine ⟨hle, fun hab => ?_⟩
  have hh := hopen hab
  change (p ∘ f ∘ e.symm) '' B ∈ 𝓝 (p (f (e.symm (e x)))) at hh
  rw [e.left_inv he] at hh
  have ht := p.symm.image_mem_nhds (p.map_source hp) hh
  rw [p.left_inv hp] at ht
  refine mem_of_superset ht ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨e.symm z, hU hz, (p.left_inv (hP hz)).symm⟩

/-- A presentation gives charts in the given topology. -/
theorem presentation_charts {L : Type} [Group L] [TopologicalSpace L] {d : ℕ}
    (p : LieGroupPresentation L d) : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) L) := by
  let := p.topologicalSpace
  let := p.group
  let := p.chartedSpace
  exact ⟨p.equiv.toHomeomorph.symm.chartedSpace⟩

/-- Transfer a Lie presentation along a bijective open continuous homomorphism. -/
theorem transfer {G L : Type} [Group G] [Group L] [TopologicalSpace G]
    [TopologicalSpace L] {d : ℕ} (f : G →* L) (hc : Continuous f) (ho : IsOpenMap f)
    (hb : Function.Bijective f) (p : LieGroupPresentation L d) :
    Nonempty (LieGroupPresentation G d) := by
  let e := MulEquiv.ofBijective f hb
  let q : G ≃ₜ* L :=
    { toMulEquiv := e
      continuous_toFun := hc
      continuous_invFun := (e.toEquiv.toHomeomorphOfContinuousOpen hc ho).continuous_symm }
  let := p.topologicalSpace
  let := p.group
  let := p.t2Space
  let := p.chartedSpace
  let := p.isManifold
  let := p.lieGroup
  exact ⟨{ carrier := p.carrier, equiv := q.trans p.equiv }⟩

/-- A quotient of at most the original dimension becomes an exact presentation
once its kernel is trivial. -/
theorem exact_presentation (h : H3) (n d : ℕ) {G M : Type} [Group G] [Group M]
    [TopologicalSpace G] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) G]
    (g : G →* M) (hc : Continuous g) (ho : IsOpenMap g) (hs : Function.Surjective g)
    (hp : LieGroupPresentation M d) (hle : d ≤ n) (hker : ∀ x, g x = 1 → x = 1) :
    Nonempty (LieGroupPresentation G n) := by
  have hi : Function.Injective g := by
    intro x y hxy
    exact div_eq_one.mp (hker _ (by rw [map_div, hxy, div_self']))
  obtain ⟨c⟩ := presentation_charts hp
  have hd := (chart_injection h n d (x := (1 : G)) univ_mem hc.continuousOn hi.injOn).1
  exact (le_antisymm hle hd) ▸ transfer g hc ho ⟨hi, hs⟩ hp

/-- Detect equality through a finer homomorphism. -/
theorem refine_eq {G L M : Type} [Group G] [Group L] [Group M]
    {f : G →* L} {g : G →* M} (hk : g.ker ≤ f.ker) {x y : G} (hxy : g x = g y) :
    f x = f y :=
  (f.div_mem_ker_iff).mp (hk ((g.div_mem_ker_iff).mpr hxy))

/-- At a maximum dimension, all finer projections take the section to a neighborhood. -/
theorem projected_section (h : H3) (a b : ℕ) {G L M : Type}
    [Group G] [Group L] [Group M] [TopologicalSpace G] [TopologicalSpace L]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin a)) L]
    [ChartedSpace (EuclideanSpace ℝ (Fin b)) M] {f : G →* L} {g : G →* M}
    {s : L → G} {U : Set L} (hs : ContinuousOn s U) (hU : U ∈ 𝓝 (1 : L))
    (hs1 : s 1 = 1) (hr : ∀ y ∈ U, f (s y) = y) (hg : Continuous g)
    (hk : g.ker ≤ f.ker) (hle : b ≤ a) : (g ∘ s) '' U ∈ 𝓝 (1 : M) := by
  have hi : InjOn (g ∘ s) U := by
    intro y hy z hz heq
    exact (hr y hy).symm.trans ((refine_eq hk heq).trans (hr z hz))
  obtain ⟨hab, hopen⟩ := chart_injection h a b hU (hg.comp_continuousOn hs) hi
  simpa only [Function.comp_apply, hs1, map_one] using hopen (le_antisymm hab hle)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Hilbert5_hilbert_fifth_problem_R2.H2 := by
  intro h1 h2 h3 h4 n hn G _ _ _ _ _ _
  obtain ⟨K, d, hK, hsmall, hq⟩ := h1 n hn G
  have hbound : ∀ i, d i ≤ n := by
    intro i
    obtain ⟨L, _, _, _, _, f, hc, ho, ht, _, ⟨p⟩⟩ := hq i
    obtain ⟨U, s, hU, hu, hs, _, hr⟩ := h2 n G L f hc ho ht
    obtain ⟨c⟩ := presentation_charts p
    have hi : InjOn s U := fun y hy z hz heq =>
      (hr y hy).symm.trans ((congrArg f heq).trans (hr z hz))
    exact (chart_injection h3 (d i) n (hU.mem_nhds hu) hs hi).1
  have hfin : (range d).Finite :=
    (finite_Iic n).subset (by rintro _ ⟨i, rfl⟩; exact hbound i)
  obtain ⟨i, hi⟩ := (range_nonempty d).csSup_mem hfin
  have hmax (j : ℕ) : d j ≤ d i := hi.symm ▸ le_csSup hfin.bddAbove (mem_range_self j)
  obtain ⟨L, _, _, _, _, f, hc, ho, ht, hfi, ⟨p⟩⟩ := hq i
  obtain ⟨U, s, hU, hu, hs, hs1, hr⟩ := h2 n G L f hc ho ht
  obtain ⟨c⟩ := presentation_charts p
  have : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace
    (EuclideanSpace ℝ (Fin n)) G
  obtain ⟨V, hv, hV⟩ := h4 G L f U s hc hU hu hs hs1 hr
  obtain ⟨k, hk⟩ := hsmall V hv
  have hstable (j : ℕ) (hij : i ≤ j) : ∀ x ∈ V, f x = 1 → x ∈ K j := by
    obtain ⟨M, _, _, _, _, g, hg, _, _, hgj, ⟨q⟩⟩ := hq j
    obtain ⟨c'⟩ := presentation_charts q
    have hker : g.ker ≤ f.ker := by rw [hgj, hfi]; exact hK hij
    rw [← hgj]
    exact hV M g hg hker
      (projected_section h3 (d i) (d j) hs (hU.mem_nhds hu) hs1 hr hg hker (hmax j))
  let m := max i k
  obtain ⟨M, _, _, _, _, g, hg, hgo, hgt, hgm, ⟨q⟩⟩ := hq m
  refine exact_presentation h3 n (d m) g hg hgo hgt q (hbound m) ?_
  intro x hx
  have hxm : x ∈ K m := hgm ▸ (show x ∈ g.ker from hx)
  have hxV := hk (hK (le_max_right i k) hxm)
  have hxf : f x = 1 := by
    change x ∈ f.ker
    rw [hfi]
    exact hK (le_max_left i k) hxm
  by_contra hne
  obtain ⟨l, hl⟩ := hsmall {x}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds
    (show (1 : G) ∉ ({x} : Set G) from Ne.symm hne))
  exact hl (hK (le_max_right i l) (hstable (max i l) (le_max_left i l) x hxV hxf)) rfl

end OMA.R_Hilbert5_hilbert_fifth_problem_R2_H2_R1
