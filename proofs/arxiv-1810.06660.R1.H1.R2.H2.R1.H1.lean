import OMAReductions.R_arxiv_1810_06660_R1_H1_R2_H2_R1

-- Credit: @ihor-sokoliuk

/-!
Maximize a deficient set to make it closed under overlap. With at most
two colors per list, adding any overlapping index preserves deficiency.
Then minimize among closed deficient sets to find a whole component.
-/

theorem OMA.solution : OMA.R_arxiv_1810_06660_R1_H1_R2_H2_R1.H1 := by
  classical
  intro α β _ _ U L small test S hSU
  by_contra! hbad
  let B := U.powerset.filter (fun A => (A.biUnion L).card < A.card)
  have hB : S ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSU,hbad⟩
  obtain ⟨A,hA,hmax⟩ := B.exists_max_image Finset.card ⟨S,hB⟩
  have closed : Disjoint (A.biUnion L) ((U \ A).biUnion L) := by
    obtain ⟨ha,hdef⟩ := Finset.mem_filter.mp hA
    have hu := Finset.mem_powerset.mp ha
    by_contra hd
    obtain ⟨i,hi,hi'⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨x,hx,hix⟩ := Finset.mem_biUnion.mp hi'
    obtain ⟨hxU,hxA⟩ := Finset.mem_sdiff.mp hx
    have hinter : 0 < (L x ∩ A.biUnion L).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_inter.mpr ⟨hix,hi⟩⟩
    have hxB : insert x A ∈ B := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hxU hu),?_⟩
      rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hxA]
      have := Finset.card_union_add_card_inter (L x) (A.biUnion L)
      have := small x hxU
      omega
    have hle := hmax _ hxB
    rw [Finset.card_insert_of_notMem hxA] at hle
    omega
  let C := B.filter (fun T => Disjoint (T.biUnion L) ((U \ T).biUnion L))
  obtain ⟨P,hP,hmin⟩ := C.exists_min_image Finset.card
    ⟨A,Finset.mem_filter.mpr ⟨hA,closed⟩⟩
  obtain ⟨hPB,hPC⟩ := Finset.mem_filter.mp hP
  obtain ⟨hpu,hdef⟩ := Finset.mem_filter.mp hPB
  have hPU := Finset.mem_powerset.mp hpu
  have smaller (T : Finset α) (hT : T ⊆ P) (hlt : T.card < P.card)
      (sep : Disjoint (T.biUnion L) ((P \ T).biUnion L)) :
      T.card ≤ (T.biUnion L).card := by
    by_contra! bad
    apply (Nat.not_le_of_lt hlt)
    apply hmin T
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hT.trans hPU),bad⟩,?_⟩
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    obtain ⟨x,hx,hix⟩ := Finset.mem_biUnion.mp hi'
    obtain ⟨hxU,hxT⟩ := Finset.mem_sdiff.mp hx
    by_cases hp : x ∈ P
    · exact Finset.disjoint_left.mp sep hi
        (Finset.mem_biUnion.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hp,hxT⟩,hix⟩)
    · exact Finset.disjoint_left.mp hPC
        (Finset.biUnion_subset_biUnion_of_subset_left L hT hi)
        (Finset.mem_biUnion.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hxU,hp⟩,hix⟩)
  apply (Nat.not_le_of_lt hdef)
  apply test P hPU (Finset.card_pos.mp (by omega)) hPC
  intro T hT hn hne sep
  have ht := smaller T hT
    (Finset.card_lt_card ⟨hT,fun h => hne (Finset.Subset.antisymm hT h)⟩) sep
  have hcard := Finset.card_sdiff_add_card_eq_card hT
  have hpos := Finset.card_pos.mpr hn
  have hr := smaller (P \ T) Finset.sdiff_subset (by omega) (by
    rw [Finset.sdiff_sdiff_eq_self hT]
    exact sep.symm)
  have hu := congrArg (fun Q : Finset α => (Q.biUnion L).card)
    (Finset.sdiff_union_of_subset hT)
  simp only [Finset.union_biUnion, Finset.card_union_of_disjoint sep.symm] at hu
  omega
