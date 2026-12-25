import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2_H2_R1

-- Credit: @ihor-sokoliuk

/-! # Independent images of groups with pairwise coprime annihilators

The groups need not be finite or cyclic. The proof isolates one coordinate
by multiplying by a scalar coprime to its annihilator. The scalar depends
on the finitely supported vector, so no infinite product is used. -/

namespace OMA.CoprimeSummands

variable {ι : Type*} {A : Type*} [AddCommGroup A]

lemma coprime_kill {x : A} {m k : ℕ} (hc : Nat.Coprime m k)
    (hm : m • x = 0) (hk : k • x = 0) : x = 0 := by
  have hd : addOrderOf x ∣ m.gcd k :=
    Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hm)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk)
  rw [hc.gcd_eq_one] at hd
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)

variable [DecidableEq ι] {β : ι → Type*} [∀ i, AddCommGroup (β i)]
  {n : ι → ℕ} (hc : ∀ i j, i ≠ j → Nat.Coprime (n i) (n j))
  (kill : ∀ i (b : β i), n i • b = 0) (f : ∀ i, β i →+ A)

include hc kill in
lemma isolate (i : ι) (v : DirectSum ι β) :
    ∃ k : ℕ, Nat.Coprime (n i) k ∧
      k • DirectSum.toAddMonoid f v = k • f i (v i) := by
  induction v using DirectSum.induction_on with
  | zero => exact ⟨1, by simp, by simp⟩
  | of j b =>
    by_cases h : i = j
    · subst j
      exact ⟨1, by simp, by simp⟩
    · refine ⟨n j, hc i j h, ?_⟩
      rw [DirectSum.toAddMonoid_of, DirectSum.of_eq_of_ne j i b h,
        ← map_nsmul, kill, map_zero, map_zero, smul_zero]
  | add v w hv hw =>
    obtain ⟨a, ha, h₁⟩ := hv
    obtain ⟨b, hb, h₂⟩ := hw
    refine ⟨a*b, ha.mul_right hb, ?_⟩
    rw [map_add, DirectSum.add_apply, map_add, smul_add, smul_add]
    exact congrArg₂ (· + ·)
      (by rw [mul_comm a b, mul_smul, h₁, mul_smul])
      (by rw [mul_smul, h₂, mul_smul])

include hc kill in
lemma independent_map (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (DirectSum.toAddMonoid f) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  apply DirectSum.ext
  intro i
  obtain ⟨k, hk, he⟩ := isolate hc kill f i v
  rw [hv, smul_zero, ← map_nsmul] at he
  have hz : k • v i = 0 := hf i (he.symm.trans (map_zero _).symm)
  exact coprime_kill hk (kill i (v i)) hz

lemma cyclic {m : ℕ} {x : A} (hx : addOrderOf x = m) :
    ∃ f : ZMod m →+ A, Function.Injective f ∧ f 1 = x := by
  let g : {g : ℤ →+ A // g (m : ℤ) = 0} :=
    ⟨zmultiplesHom A x, by
      change (m : ℤ) • x = 0
      rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hx]⟩
  refine ⟨ZMod.lift m g, ?_, ?_⟩
  · rw [ZMod.lift_injective]
    intro a ha
    change a • x = 0 at ha
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hx, addOrderOf_dvd_iff_zsmul_eq_zero]
  · rw [← Int.cast_one (R := ZMod m), ZMod.lift_coe]
    change (1 : ℤ) • x = x
    exact one_smul _ _

/-- The embedding may be chosen with any prescribed generators having
exactly the specified orders. -/
lemma prescribed (m : ι → ℕ) (h : ∀ i j, i ≠ j → Nat.Coprime (m i) (m j))
    (x : ι → A) (hx : ∀ i, addOrderOf (x i) = m i) :
    ∃ F : (DirectSum ι (fun i => ZMod (m i))) →+ A, Function.Injective F ∧
      ∀ i, F (DirectSum.of (fun j => ZMod (m j)) i 1) = x i := by
  choose g hg he using fun i => cyclic (hx i)
  have kill' (i : ι) (b : ZMod (m i)) : m i • b = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  refine ⟨DirectSum.toAddMonoid g, independent_map h kill' g hg, ?_⟩
  intro i
  rw [DirectSum.toAddMonoid_of, he]

/-- Every finite set of the generators also realizes the product order. -/
lemma product_order (m : ι → ℕ) (h : ∀ i j, i ≠ j → Nat.Coprime (m i) (m j))
    (x : ι → A) (hx : ∀ i, addOrderOf (x i) = m i) (s : Finset ι) :
    addOrderOf (∑ i ∈ s, x i) = ∏ i ∈ s, m i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have comm : AddCommute (x i) (∑ j ∈ s, x j) := add_comm _ _
    have co : Nat.Coprime (addOrderOf (x i)) (addOrderOf (∑ j ∈ s, x j)) := by
      rw [hx, ih, Nat.coprime_prod_right_iff]
      intro j hj
      exact h i j (fun e => hi (e.symm ▸ hj))
    rw [Finset.sum_insert hi, Finset.prod_insert hi,
      comm.addOrderOf_add_eq_mul_addOrderOf_of_coprime co, hx, ih]

end OMA.CoprimeSummands

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2_H2_R1.H1 := by
  classical
  intro ι n A _ hc h
  choose x hx using h
  obtain ⟨F, hF, _⟩ := OMA.CoprimeSummands.prescribed n hc x hx
  exact ⟨F, hF⟩
