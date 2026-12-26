import OMAReductions.R_wpc_smale_6_central_configurations_R2_H2_R1_H2_R2

-- Credit: @ihor-sokoliuk
/-!
# Baire transfer for bounded projections

No uniform bound on the source witnesses is assumed.
-/

open Set

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R2_H2_R1_H2_R2.H1 := by
  intro E _ _ o S f closed cont pos K
  have compact (N : ℕ) : IsCompact (K N) :=
    ((isCompact_closedBall o (N : ℝ)).inter_left closed).image cont
  have cover : f '' S = ⋃ N, K N := by
    ext t
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨N,hN⟩ := exists_nat_gt (dist z o)
      exact mem_iUnion.mpr ⟨N,z,⟨hz,hN.le⟩,rfl⟩
    intro ht
    obtain ⟨N,z,⟨hz,_⟩,eq⟩ := mem_iUnion.mp ht
    exact ⟨z,hz,eq⟩
  refine ⟨compact,cover,?_⟩
  constructor
  · intro thin l r _ hlr
    have dense : Dense ((f '' S)ᶜ) := by
      rw [cover, compl_iUnion]
      exact dense_iInter_of_isOpen (fun N => (compact N).isClosed.isOpen_compl)
        (fun N => interior_eq_empty_iff_dense_compl.mp (thin N))
    exact dense.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hlr)
  intro miss N
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨z,⟨hz,_⟩,rfl⟩ := (interior_subset ht : t ∈ K N)
  obtain ⟨l,r,⟨hl,hr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨u,hu,hu'⟩ := miss (f z) r (pos z hz) hr
  apply hu'
  rw [cover]
  exact mem_iUnion.mpr ⟨N,sub ⟨hl.trans hu.1,hu.2⟩⟩
