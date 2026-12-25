import OMAReductions.R_OpenQuantumProblem35_ame_8_4_open_R2_H1_R1

/-!
# Parity descent on the range of an integral relation map

The coefficient sum modulo two factors through the image exactly when
it kills the kernel. The converse uses the given subgroup's inclusion.
-/

-- Credit: @ihor-sokoliuk

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_8_4_open_R2_H1_R1.H1 := by
  intro A I _ r
  constructor
  · rintro ⟨L, g, hr⟩ c hc
    let t : I → L := fun i => ⟨r i, (hr i).choose⟩
    have ht (i : I) : g (t i) = 1 := (hr i).choose_spec
    have zero : c.sum (fun i z => z • t i) = 0 := by
      apply L.subtype_injective
      simp only [Finsupp.sum, map_sum, map_zsmul, map_zero]
      exact hc
    have eq := congrArg g zero
    rw [← ZMod.intCast_eq_zero_iff_even]
    simpa only [Finsupp.sum, map_sum, map_zsmul, ht, zsmul_eq_mul, mul_one,
      map_zero, Int.cast_sum] using eq
  · intro h
    let f : (I →₀ ℤ) →+ A := Finsupp.liftAddHom fun i => zmultiplesHom A (r i)
    let s : (I →₀ ℤ) →+ ZMod 2 :=
      Finsupp.liftAddHom fun _ => zmultiplesHom (ZMod 2) 1
    have hk : f.rangeRestrict.ker ≤ s.ker := by
      intro c hc
      have hf : f c = 0 := congrArg Subtype.val (AddMonoidHom.mem_ker.mp hc)
      have hev := (ZMod.intCast_eq_zero_iff_even).mpr (h c hf)
      apply AddMonoidHom.mem_ker.mpr
      simpa only [s, Finsupp.liftAddHom_apply, Finsupp.sum, zmultiplesHom_apply,
        zsmul_eq_mul, mul_one, Int.cast_sum] using hev
    let g := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨s, hk⟩
    refine ⟨f.range, g, ?_⟩
    intro i
    have he : f (Finsupp.single i 1) = r i := by
      simp only [f, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
    refine ⟨⟨Finsupp.single i 1, he⟩, ?_⟩
    have eq : (⟨r i, ⟨Finsupp.single i 1, he⟩⟩ : f.range) =
        f.rangeRestrict (Finsupp.single i 1) := Subtype.ext he.symm
    rw [eq]
    change f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨s, hk⟩
      (f.rangeRestrict (Finsupp.single i 1)) = 1
    rw [AddMonoidHom.liftOfSurjective, AddMonoidHom.liftOfRightInverse_comp_apply]
    simp only [s, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
