import OMAReductions.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1_H2_R1_H2_R2

-- Credit: @ihor-sokoliuk

/-! # Gluing finitely many disjoint perturbations of a diffeomorphism -/

open scoped ContDiff Manifold Topology
open OMA.S_opg_closing_lemma_for_diffeomorphism_dynamical_systems

namespace OMA.ClosingPatches

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euclidean d) M]
    {r : ℕ∞}

/-- Insert a patch T into a map h which already agrees locally with f
on T. Outside T the intermediate point cannot enter T by injectivity of h. -/
lemma insert_patch (f h a : Diffeomorph (𝓡 d) (𝓡 d) M M r)
    (T : Set M) (hc : IsClosed T) (ha : Set.EqOn a f Tᶜ)
    (hh : ∀ x ∈ T, (h : M → M) =ᶠ[𝓝 x] (f : M → M)) :
    ∃ g : Diffeomorph (𝓡 d) (𝓡 d) M M r,
      (∀ x ∈ T, (g : M → M) =ᶠ[𝓝 x] (a : M → M)) ∧
      (∀ x ∉ T, (g : M → M) =ᶠ[𝓝 x] (h : M → M)) := by
  let g := (h.trans f.symm).trans a
  have outside (x : M) (hx : x ∉ T) : g x = h x := by
    have hy : f.symm (h x) ∉ T := by
      intro hmem
      have he : h (f.symm (h x)) = h x :=
        (hh _ hmem).eq_of_nhds.trans (f.apply_symm_apply (h x))
      have he' : f.symm (h x) = x := h.toEquiv.injective he
      exact hx (he' ▸ hmem)
    exact (ha (show f.symm (h x) ∈ Tᶜ from hy)).trans (f.apply_symm_apply (h x))
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    filter_upwards [hh x hx] with y hy
    change a (f.symm (h y)) = a y
    rw [hy, f.symm_apply_apply]
  · intro x hx
    filter_upwards [hc.isOpen_compl.mem_nhds (show x ∈ Tᶜ from hx)] with y hy
    exact outside y hy

/-- Keep the neighborhood agreement both on previously processed patches
and at every point still outside. This invariant permits further insertion
without any change of the already prescribed local maps. -/
lemma glue_finset (f : Diffeomorph (𝓡 d) (𝓡 d) M M r)
    {ι : Type} (S : ι → Set M) (a : ι → Diffeomorph (𝓡 d) (𝓡 d) M M r)
    (hc : ∀ i, IsClosed (S i)) (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (ha : ∀ i, Set.EqOn (a i) f (S i)ᶜ) (u : Finset ι) :
    ∃ g : Diffeomorph (𝓡 d) (𝓡 d) M M r,
      (∀ i ∈ u, ∀ x ∈ S i, (g : M → M) =ᶠ[𝓝 x] (a i : M → M)) ∧
      (∀ x, (∀ i ∈ u, x ∉ S i) → (g : M → M) =ᶠ[𝓝 x] (f : M → M)) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    exact ⟨f, fun i hi => (Finset.notMem_empty i hi).elim,
      fun _ _ => Filter.EventuallyEq.rfl⟩
  | @insert i u hi ih =>
    obtain ⟨h, hin, hout⟩ := ih
    have sep (j : ι) (hj : j ∈ u) : Disjoint (S i) (S j) :=
      hd i j (by intro e; exact hi (e.symm ▸ hj))
    have hh (x : M) (hx : x ∈ S i) : (h : M → M) =ᶠ[𝓝 x] (f : M → M) :=
      hout x (fun j hj hjx => Set.disjoint_left.mp (sep j hj) hx hjx)
    obtain ⟨g, on_i, off_i⟩ := insert_patch f h (a i) (S i) (hc i) (ha i) hh
    refine ⟨g, ?_, ?_⟩
    · intro j hj x hx
      rcases Finset.mem_insert.mp hj with rfl | hu
      · exact on_i x hx
      · have hxi : x ∉ S i := fun hxi => Set.disjoint_left.mp (sep j hu) hxi hx
        exact (off_i x hxi).trans (hin j hu x hx)
    · intro x hx
      exact (off_i x (hx i (Finset.mem_insert_self _ _))).trans
        (hout x (fun j hj => hx j (Finset.mem_insert_of_mem hj)))

end OMA.ClosingPatches

theorem OMA.solution : OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1_H2_R1_H2_R2.H1 := by
  intro d M _ _ r f ι _ S a hc hd ha
  obtain ⟨g, hin, hout⟩ := OMA.ClosingPatches.glue_finset f S a hc hd ha Finset.univ
  exact ⟨g, fun i => hin i (Finset.mem_univ i), fun x hx => hout x (fun i _ => hx i)⟩
