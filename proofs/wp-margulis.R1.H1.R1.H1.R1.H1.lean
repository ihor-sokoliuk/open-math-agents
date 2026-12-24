import OMAReductions.R_wp_margulis_R1_H1_R1_H1_R1

-- Credit: @ihor-sokoliuk

/-!
Saturate the countable open basis by the smaller semigroup. Finite
measure upgrades inclusion of preimages to equality almost everywhere.
A common multiplier then gives invariance under every allowed motion.
-/

open MeasureTheory TopologicalSpace

theorem OMA.solution : OMA.R_wp_margulis_R1_H1_R1_H1_R1.H1 := by
  classical
  intro G X _ _ _ _ _ _ _ _ _ P C pne sub mul shift
  obtain ⟨D,hcount,hd⟩ := exists_countable_dense C
  refine ⟨Subtype.val '' D, ?_, hcount.image _, ?_⟩
  · rintro _ ⟨a,_,rfl⟩
    exact a.property
  intro μ hp hi he hs
  have hit (U : Set X) (hu : IsOpen U) (hne : U.Nonempty) :
      ∀ᵐ x ∂μ, ∃ a ∈ C, a • x ∈ U := by
    let S := {x : X | ∃ a ∈ C, a • x ∈ U}
    have hop : IsOpen S := by
      have eq : S = ⋃ a ∈ C, (fun x : X => a • x) ⁻¹' U := by ext; simp [S]
      rw [eq]
      exact isOpen_iUnion fun a => isOpen_iUnion fun _ => hu.preimage (continuous_const_smul a)
    have hm := hop.measurableSet
    have hneS : S.Nonempty := by
      obtain ⟨a,ha⟩ := pne
      obtain ⟨b,hb,_⟩ := shift a ha
      obtain ⟨y,hy⟩ := hne
      exact ⟨b⁻¹ • y,b,hb,by simpa using hy⟩
    have eq (b : G) (hb : b ∈ C) : (fun x : X => b • x) ⁻¹' S =ᵐ[μ] S := by
      have hi' := hi b (sub hb)
      apply ae_eq_of_subset_of_measure_ge _ (hi'.measure_preimage hm.nullMeasurableSet).symm.le
        (hi'.measurable hm).nullMeasurableSet (measure_ne_top _ _)
      rintro x ⟨c,hc,hx⟩
      exact ⟨c*b,mul c hc b hb,by rw [mul_smul]; exact hx⟩
    have one : μ S = 1 := by
      apply (he S hm ?_).resolve_left (hs S hop hneS)
      intro a ha
      obtain ⟨b,hb,hba⟩ := shift a ha
      have h := (hi a ha).quasiMeasurePreserving.preimage_ae_eq (eq b hb)
      have h' : (fun x : X => a • x) ⁻¹' ((fun x : X => b • x) ⁻¹' S) =ᵐ[μ] S := by
        simpa only [Set.preimage_preimage,Function.comp_def,mul_smul] using eq (b*a) hba
      exact h.symm.trans h'
    exact (mem_ae_iff_prob_eq_one hm).mpr one
  have hall : ∀ᵐ x ∂μ, ∀ U ∈ countableBasis X, ∃ a ∈ C, a • x ∈ U :=
    (ae_ball_iff (countable_countableBasis X)).mpr fun U hU =>
      hit U (isOpen_of_mem_countableBasis hU) (nonempty_of_mem_countableBasis hU)
  filter_upwards [hall] with x hx
  apply dense_iff_inter_open.mpr
  rintro U hu ⟨y,hy⟩
  obtain ⟨V,hV,_,hsub⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hy hu
  obtain ⟨a,ha,hax⟩ := hx V hV
  have hcont : Continuous (fun c : C => c.val • x) :=
    continuous_subtype_val.smul continuous_const
  obtain ⟨b,hb,hbD⟩ := hd.inter_open_nonempty _
    (hu.preimage hcont) ⟨⟨a,ha⟩,hsub hax⟩
  exact ⟨b.val • x,hb,b.val,⟨b,hbD,rfl⟩,rfl⟩
