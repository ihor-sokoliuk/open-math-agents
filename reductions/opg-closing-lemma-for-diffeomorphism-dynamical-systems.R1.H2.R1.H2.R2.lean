import OMAReductions.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1_H2_R1

-- Credit: @ihor-sokoliuk

/-! # Closing a prescribed itinerary by gluing disjoint perturbations -/

open scoped ContDiff Manifold Topology
open OMA.S_opg_closing_lemma_for_diffeomorphism_dynamical_systems

namespace OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1_H2_R1_H2_R2

/-- Disjoint closed patches can be glued with exact agreement on a
neighborhood of every point of each patch, including its boundary. -/
def H1 : Prop :=
  ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euclidean d) M]
    (r : ℕ∞) (f : Diffeomorph (𝓡 d) (𝓡 d) M M r) (ι : Type) [Fintype ι]
    (S : ι → Set M) (a : ι → Diffeomorph (𝓡 d) (𝓡 d) M M r),
    (∀ i, IsClosed (S i)) → (∀ i j, i ≠ j → Disjoint (S i) (S j)) →
    (∀ i, Set.EqOn (a i) f (S i)ᶜ) →
    ∃ g : Diffeomorph (𝓡 d) (𝓡 d) M M r,
      (∀ i, ∀ x ∈ S i, (g : M → M) =ᶠ[𝓝 x] (a i : M → M)) ∧
      (∀ x, (∀ i, x ∉ S i) → (g : M → M) =ᶠ[𝓝 x] (f : M → M))

/-- Find a cycle of distinct sites. Each changed step is realized in
isolation on its own patch. Only the chart tests over that patch are
required. An unchanged step may take the singleton of its starting site. -/
def H2 : Prop :=
  ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Euclidean d) M] [IsManifold (𝓡 d) ∞ M] [CompactSpace M], 1 ≤ d →
    ∀ r : ℕ∞, 1 ≤ r → ∀ (f : Diffeomorph (𝓡 d) (𝓡 d) M M r) (p : M),
      (∀ U : Set M, U ∈ 𝓝 p → ∀ N : ℕ,
        ∃ n : ℕ, N < n ∧ (U ∩ ((f : M → M)^[n]) ⁻¹' U).Nonempty) →
      (∀ n : ℕ, 0 < n → ((f : M → M)^[n]) p ≠ p) →
      ∀ (o m : ℕ), 1 ≤ o → (o : ℕ∞) ≤ r → ∀ (s t : Fin m → M) (K : Fin m → Set (Euclidean d)),
        (∀ j, IsCompact (K j) ∧ FitsCharts d f (s j) (t j) (K j)) → ∀ k : ℕ,
        ∃ (n : ℕ) (x : ℕ → M) (S : Fin n → Set M), 2 ≤ n ∧ x 0 = p ∧ x n = p ∧
          (∀ i, IsClosed (S i)) ∧ (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
          (∀ i : Fin n, x i ∈ S i) ∧
          ∀ i : Fin n, f (x i) = x (i.val + 1) ∨
            ∃ a : Diffeomorph (𝓡 d) (𝓡 d) M M r,
              Set.EqOn a f (S i)ᶜ ∧ a (x i) = x (i.val + 1) ∧
              ∀ j, ∀ z ∈ K j, (chartAt (Euclidean d) (s j)).symm z ∈ S i →
                a ((chartAt (Euclidean d) (s j)).symm z) ∈ (chartAt (Euclidean d) (t j)).source ∧
                ∀ l ≤ o, ‖iteratedFDeriv ℝ l (inCharts d a (s j) (t j)) z -
                  iteratedFDeriv ℝ l (inCharts d f (s j) (t j)) z‖ < 1 / ((k : ℝ) + 1)

/-- Equality near a point of a source chart propagates through both chart
changes, so it gives equality at every derivative order, including zero. -/
lemma chart_derivatives {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euclidean d) M] {g a : M → M} {s : M} (t : M)
    {z : Euclidean d} (hz : z ∈ (chartAt (Euclidean d) s).target)
    (h : g =ᶠ[𝓝 ((chartAt (Euclidean d) s).symm z)] a) (l : ℕ) :
    iteratedFDeriv ℝ l (inCharts d g s t) z =
      iteratedFDeriv ℝ l (inCharts d a s t) z := by
  have hc := (chartAt (Euclidean d) s).symm.continuousAt hz
  have he : inCharts d g s t =ᶠ[𝓝 z] inCharts d a s t := by
    filter_upwards [h.comp_tendsto hc] with w hw
    exact congrArg (chartAt (Euclidean d) t) hw
  exact (he.iteratedFDeriv ℝ l).eq_of_nhds

/-- A different local comparison map is allowed at every test point.
No estimate is added across the patches. -/
lemma chart_transfer {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euclidean d) M] {f g : M → M} {s t : M}
    {K : Set (Euclidean d)} {o : ℕ} {ε : ℝ} (hf : FitsCharts d f s t K)
    (h : ∀ z ∈ K, ∃ a : M → M,
      g =ᶠ[𝓝 ((chartAt (Euclidean d) s).symm z)] a ∧
      a ((chartAt (Euclidean d) s).symm z) ∈ (chartAt (Euclidean d) t).source ∧
      ∀ l ≤ o, ‖iteratedFDeriv ℝ l (inCharts d a s t) z -
        iteratedFDeriv ℝ l (inCharts d f s t) z‖ < ε) :
    FitsCharts d g s t K ∧ ∀ l ≤ o, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ l (inCharts d g s t) z -
        iteratedFDeriv ℝ l (inCharts d f s t) z‖ < ε := by
  refine ⟨⟨hf.1, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨a, he, ha, _⟩ := h z hz
    change g ((chartAt (Euclidean d) s).symm z) ∈ _
    rw [he.eq_of_nhds]
    exact ha
  · intro l hl z hz
    obtain ⟨a, he, _, ha⟩ := h z hz
    rw [chart_derivatives t (hf.1 hz) he l]
    exact ha l hl

lemma iterate_sites {M : Type} (g : M → M) (x : ℕ → M) {n : ℕ}
    (step : ∀ i : Fin n, g (x i) = x (i.val + 1)) :
    g^[n] (x 0) = x n := by
  have aux : ∀ k ≤ n, g^[k] (x 0) = x k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro h
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact step ⟨k, h⟩
  exact aux n le_rfl

theorem main : H1 → H2 →
    OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1_H2_R1.H2 := by
  intro glue cycle d M _ _ _ _ _ _ hd r hr f p hnw hper o m ho hor s t K hK k
  obtain ⟨n, x, S, hn, hzero, hend, hc, hdj, hx, ha⟩ :=
    cycle d M hd r hr f p hnw hper o m ho hor s t K hK k
  let good := fun (a : M → M) (j : Fin m) (z : Euclidean d) =>
    a ((chartAt (Euclidean d) (s j)).symm z) ∈ (chartAt (Euclidean d) (t j)).source ∧
    ∀ l ≤ o, ‖iteratedFDeriv ℝ l (inCharts d a (s j) (t j)) z -
      iteratedFDeriv ℝ l (inCharts d f (s j) (t j)) z‖ < 1 / ((k : ℝ) + 1)
  have base (j : Fin m) (z : Euclidean d) (hz : z ∈ K j) : good f j z := by
    refine ⟨(hK j).2.2 hz, fun l _ => ?_⟩
    rw [sub_self, norm_zero]
    positivity
  have pieces : ∀ i : Fin n, ∃ a : Diffeomorph (𝓡 d) (𝓡 d) M M r,
      Set.EqOn a f (S i)ᶜ ∧ a (x i) = x (i.val + 1) ∧
        ∀ j, ∀ z ∈ K j, (chartAt (Euclidean d) (s j)).symm z ∈ S i → good a j z := by
    intro i
    rcases ha i with h | h
    · exact ⟨f, fun _ _ => rfl, h, fun j z hz _ => base j z hz⟩
    · exact h
  choose a hout hstep htest using pieces
  obtain ⟨g, hg, hf⟩ := glue d M r f (Fin n) S a hc hdj hout
  refine ⟨g, ⟨n, by omega, ?_⟩, fun j => chart_transfer (hK j).2 ?_⟩
  · have steps (i : Fin n) : g (x i) = x (i.val + 1) :=
      (hg i _ (hx i)).eq_of_nhds.trans (hstep i)
    have h := iterate_sites g x steps
    rw [hzero, hend] at h
    exact h
  · intro z hz
    let y := (chartAt (Euclidean d) (s j)).symm z
    by_cases h : ∃ i, y ∈ S i
    · obtain ⟨i, hi⟩ := h
      exact ⟨a i, hg i y hi, htest i j z hz hi⟩
    · exact ⟨f, hf y (fun i hi => h ⟨i, hi⟩), base j z hz⟩

end OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1_H2_R1_H2_R2
