import OMAReductions.R_Hilbert5_hilbert_fifth_problem_R2_H2_R1

/-!
# Uniform kernel control for a local section

Project the continuous residual into each refinement. It lies in the image of the
coarse kernel, where the identity is isolated by the projected section. On a connected
neighborhood of the identity chosen before fixing the refinement it is constant.
-/

-- Credit: @ihor-sokoliuk

open Set Topology Filter OMA.R_Hilbert5_hilbert_fifth_problem_R2_H2_R1

theorem OMA.solution : OMA.R_Hilbert5_hilbert_fifth_problem_R2_H2_R1.H4 := by
  intro G L _ _ _ _ _ _ f U s hc ho hu hs hs1 hr
  have hpre : f ⁻¹' U ∈ 𝓝 (1 : G) :=
    (ho.preimage hc).mem_nhds (by simpa using hu)
  obtain ⟨V, ⟨hv, h1, hconn⟩, hsub⟩ :=
    (LocallyConnectedSpace.open_connected_basis (1 : G)).mem_iff.mp hpre
  have hm : MapsTo f V U := hsub
  let r : G → G := fun y => y / s (f y)
  have hrc : ContinuousOn r V := continuousOn_id.div' (hs.comp hc.continuousOn hm)
  have hr1 : r 1 = 1 := by simp [r, hs1]
  have hrk (y) (hy : y ∈ V) : f (r y) = 1 := by
    simp only [r, map_div, hr (f y) (hm hy), div_self']
  refine ⟨V, hv.mem_nhds h1, ?_⟩
  intro M _ _ _ g hg hker him x hx hfx
  obtain ⟨W, hW, hw, hw1⟩ := mem_nhds_iff.mp him
  let A := (g ∘ r) '' V
  have hA : IsPreconnected A :=
    hconn.isPreconnected.image _ (hg.comp_continuousOn hrc)
  have ha1 : (1 : M) ∈ A := ⟨1, h1, by simp [hr1]⟩
  have hax : g x ∈ A := ⟨x, hx, by simp [r, hfx, hs1]⟩
  have hcover : A ⊆ W ∪ {1}ᶜ := by
    intro y _
    by_cases hy : y = 1
    · exact Or.inl (hy.symm ▸ hw1)
    · exact Or.inr hy
  by_contra hne
  obtain ⟨_, ⟨y, hy, rfl⟩, hw', hne'⟩ :=
    hA W {1}ᶜ hw isClosed_singleton.isOpen_compl hcover
      ⟨1, ha1, hw1⟩ ⟨g x, hax, hne⟩
  obtain ⟨z, hz, hz'⟩ := hW hw'
  have hz1 : z = 1 := (hr z hz).symm.trans ((refine_eq hker hz').trans (hrk y hy))
  apply hne'
  change g (r y) = 1
  exact hz'.symm.trans (by simp [hz1, hs1])
