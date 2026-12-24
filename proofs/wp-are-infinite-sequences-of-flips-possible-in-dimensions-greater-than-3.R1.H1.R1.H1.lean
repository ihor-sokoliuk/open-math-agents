import OMAReductions.R_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_R1_H1_R1

-- Credit: @ihor-sokoliuk

/-!
Compare the height of a point inside Z with its height in the
ambient scheme. Every point of Z has coheight at least two, leaving
room for at most two strict specializations. A given strict pair gives
the lower bound.
-/

open AlgebraicGeometry Order TopologicalSpace

theorem OMA.solution : OMA.R_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_R1_H1_R1.H1 := by
  intro X _ dim Z hZ proper avoid pair
  have : QuasiSober Z := hZ.isClosedEmbedding_subtypeVal.quasiSober
  let e : IrreducibleCloseds Z ≃o Z :=
    { toEquiv := (irreducibleSetEquivPoints (α := Z)).toEquiv
      map_rel_iff' := by
        intro s t
        change (irreducibleSetEquivPoints t : Z).val ⤳
          (irreducibleSetEquivPoints s : Z).val ↔ s ≤ t
        rw [Topology.IsInducing.subtypeVal.specializes_iff]
        exact (irreducibleSetEquivPoints (α := Z)).map_rel_iff }
  have hd : krullDim X = 4 :=
    (krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))).symm.trans dim
  have eq : topologicalKrullDim Z = krullDim Z :=
    krullDim_eq_of_orderIso e
  have lower : 1 ≤ krullDim Z := by
    obtain ⟨x,hx,y,hy,hlt⟩ := pair
    have le := height_add_one_le (show (⟨x,hx⟩ : Z) < ⟨y,hy⟩ from hlt)
    have one : (1 : ℕ∞) ≤ height (⟨y,hy⟩ : Z) :=
      le_trans (le_add_self) le
    exact le_trans (WithBot.coe_le_coe.mpr one) (height_le_krullDim _)
  have upper : krullDim Z ≤ 2 := by
    rw [krullDim_eq_iSup_height]
    apply iSup_le
    intro z
    have hn : coheight z.val ≠ 0 := by
      rw [coheight_ne_zero]
      intro h
      have ht : (⊤ : X) ∈ Z := (Scheme.le_iff_specializes.mp (h le_top)).mem_closed hZ z.property
      exact proper (Set.eq_univ_of_forall fun x =>
        (genericPoint_specializes x).mem_closed hZ ht)
    have two : 2 ≤ coheight z.val := by
      by_contra! h
      exact avoid _ z.property (le_antisymm (ENat.lt_two_iff.mp h)
        (one_le_iff_ne_zero.mpr hn))
    have total : height z.val + coheight z.val ≤ 4 := by
      rw [krullDim_eq_iSup_height_add_coheight_of_nonempty] at hd
      have bound : ((⨆ x : X, height x + coheight x) : ℕ∞) = 4 :=
        WithBot.coe_injective hd
      exact (le_iSup (fun x : X => height x + coheight x) z.val).trans bound.le
    have hmono := height_le_height_apply_of_strictMono (Subtype.val : Z → X)
      (Subtype.strictMono_coe _) z
    have hz : height z + 2 ≤ (2 : ℕ∞) + 2 :=
      (add_le_add hmono two).trans (total.trans (by norm_num))
    have hle := (ENat.add_le_add_iff_right (by norm_num : (2 : ℕ∞) ≠ ⊤)).mp hz
    exact WithBot.coe_le_coe.mpr hle
  have : Nonempty Z := by
    obtain ⟨x,hx,_⟩ := pair
    exact ⟨⟨x,hx⟩⟩
  rw [eq]
  rw [krullDim_eq_iSup_height_of_nonempty] at lower upper ⊢
  let t := ⨆ z : Z, height z
  have h1 : 1 ≤ t := WithBot.coe_le_coe.mp lower
  have h2 : t ≤ 2 := WithBot.coe_le_coe.mp upper
  rcases h2.eq_or_lt with h|h
  · exact Or.inr (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) h)
  · exact Or.inl (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞))
      (le_antisymm (ENat.lt_two_iff.mp h) h1))
