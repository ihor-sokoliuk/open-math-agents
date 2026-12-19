import OMAReductions.R_arxiv_2408_12441_R1

-- Reduction arxiv-2408.12441.R1.H2.R2
-- Credit: @ihor-sokoliuk

/-!
Coprime-degree descent for a relative symmetric Galois group.

The normal subgroup Gal(L/K) acts on itself by conjugation. Conditional on H1,
this identifies a quotient of Gal(L/F) with the same symmetric group. For its
fixed-kernel field M the degree is coprime to [K:F].

We allow auxiliary ramification in K/F. At a nonexceptional finite prime one
unramified relative lift gives e(L/F) = e(K/F), and e(M/F) divides both degrees.
At infinity the odd degree of K/F preserves multiplicities, and one unramified
relative lift suffices by Galois symmetry. The single exception is in the
disjoint union of finite and infinite places of F.

The extension construction H2 is a separate arithmetic hypothesis. It allows
several relative ramified places over one base place. No conditional prime-value
theorem is used. The tower argument at infinity also uses the parent lemma from
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2408.12441.R1.lean
-/

namespace OMA.R_arxiv_2408_12441_R1_H2_R2

open NumberField IntermediateField OMA.S_arxiv_2408_12441
open scoped NumberField

/-- Innerness for symmetric groups in degrees beyond the exceptional degree six. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → Function.Surjective (MulAut.conj (G := Equiv.Perm (Fin n)))

/-- A relative symmetric extension in a Galois tower of coprime degrees.
Over each nonexceptional base place one unramified relative witness is enough. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), ∃ n ≥ N,
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L),
      FiniteDimensional F L ∧ IsGalois F L ∧
      ∃ K : IntermediateField F L, IsGalois F K ∧
      Nat.Coprime (Module.finrank F K) n.factorial ∧
      Nonempty ((L ≃ₐ[K] L) ≃* Equiv.Perm (Fin n)) ∧
      ∃ b : Place F,
        (∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 F), Sum.inl p ≠ b →
          ∃ q : Ideal (𝓞 K), q.IsPrime ∧ q.LiesOver p.asIdeal ∧
            Algebra.IsUnramifiedIn (𝓞 L) q) ∧
        (∀ w : InfinitePlace F, Sum.inr w ≠ b →
          ∃ v : InfinitePlace K, v.comap (algebraMap F K) = w ∧
            InfinitePlace.IsUnramifiedIn L v)

/-- The center of a symmetric group of degree at least three is trivial. -/
theorem conj_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (MulAut.conj (G := Equiv.Perm (Fin n))) := by
  classical
  rw [← MonoidHom.ker_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro σ hσ
  change MulAut.conj σ = 1 at hσ
  change σ = 1
  ext x : 1
  change σ x = x
  by_contra hne
  have hcard : ({x,σ x} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    simp [Finset.card_insert_of_notMem, Ne.symm hne]
    omega
  obtain ⟨y,_, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  let τ : Equiv.Perm (Fin n) := Equiv.swap (σ x) y
  have hcomm : σ * τ = τ * σ := by
    have he : σ * τ * σ⁻¹ = τ := by rw [← MulAut.conj_apply, hσ]; rfl
    exact mul_inv_eq_iff_eq_mul.mp he
  have he := Equiv.congr_fun hcomm x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    show τ x = x from Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) (Ne.symm hy.1),
    show τ (σ x) = y from Equiv.swap_apply_left ..] at he
  exact hy.2 he.symm

/-- Transport conjugation on the relative group back to permutations.
The resulting homomorphism extends the given identification of the normal subgroup. -/
theorem symmetric_retract {G : Type} [Group G] (H : Subgroup G) [H.Normal]
    {n : ℕ} (hn : 7 ≤ n) (e : H ≃* Equiv.Perm (Fin n)) (hi : H1) :
    ∃ φ : G →* Equiv.Perm (Fin n), (∀ h : H, φ h = e h) ∧ Function.Surjective φ := by
  let c : Equiv.Perm (Fin n) ≃* MulAut (Equiv.Perm (Fin n)) :=
    MulEquiv.ofBijective MulAut.conj ⟨conj_injective (by omega), hi n hn⟩
  let φ : G →* Equiv.Perm (Fin n) := c.symm.toMonoidHom.comp
    ((MulAut.congr e).toMonoidHom.comp (MulAut.conjNormal (H := H)))
  have hr (h : H) : φ h = e h := by
    apply c.injective
    change c (c.symm (MulAut.congr e (MulAut.conjNormal h.val))) = MulAut.conj (e h)
    rw [c.apply_symm_apply, MulAut.conjNormal_val]
    ext x : 1
    simp [MulAut.congr_apply, MulAut.conj_apply]
  refine ⟨φ, hr, fun σ => ⟨e.symm σ, ?_⟩⟩
  rw [hr, e.apply_symm_apply]

/-- In a Galois extension the finite ramification index divides the degree. -/
theorem index_dvd_degree (F K : Type) [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] [FiniteDimensional F K] [IsGalois F K] (p : Ideal (𝓞 F)) [p.IsPrime] :
    p.ramificationIdxIn (𝓞 K) ∣ Module.finrank F K := by
  rw [← IsGalois.card_aut_eq_finrank, ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    p (𝓞 K) (K ≃ₐ[F] K)]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- One unramified prime of K above p identifies the absolute ramification
indices in L and K because both extensions are Galois over F. -/
theorem same_index (F K L : Type) [Field F] [Field K] [Field L]
    [NumberField F] [NumberField K] [NumberField L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    [FiniteDimensional F K] [FiniteDimensional F L] [IsGalois F K] [IsGalois F L]
    (p : Ideal (𝓞 F)) [p.IsPrime] (q : Ideal (𝓞 K)) [q.IsPrime] [q.LiesOver p]
    (hu : Algebra.IsUnramifiedIn (𝓞 L) q) :
    p.ramificationIdxIn (𝓞 L) = p.ramificationIdxIn (𝓞 K) := by
  obtain ⟨r⟩ := (inferInstance : Nonempty (q.primesOver (𝓞 L)))
  let : r.val.IsPrime := r.property.1
  let : r.val.LiesOver q := r.property.2
  let : r.val.LiesOver p := Ideal.LiesOver.trans r.val q p
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p q (K ≃ₐ[F] K),
    Ideal.ramificationIdxIn_eq_ramificationIdx p r.val (L ≃ₐ[F] L),
    Ideal.ramificationIdx_tower (R := 𝓞 F) q r.val, hu.ramificationIdx_eq_one r.property.2,
    mul_one]

/-- Ramification from the auxiliary layer disappears in any coprime-degree
Galois subextension M/F. -/
theorem finite_descent (F K L M : Type) [Field F] [Field K] [Field L] [Field M]
    [NumberField F] [NumberField K] [NumberField L] [NumberField M]
    [Algebra F K] [Algebra F L] [Algebra F M] [Algebra K L] [Algebra M L]
    [IsScalarTower F K L] [IsScalarTower F M L]
    [FiniteDimensional F K] [FiniteDimensional F L] [FiniteDimensional F M]
    [IsGalois F K] [IsGalois F L] [IsGalois F M]
    (hc : Nat.Coprime (Module.finrank F K) (Module.finrank F M))
    (p : Ideal (𝓞 F)) [p.IsPrime] (q : Ideal (𝓞 K)) [q.IsPrime] [q.LiesOver p]
    (hu : Algebra.IsUnramifiedIn (𝓞 L) q) : Algebra.IsUnramifiedIn (𝓞 M) p := by
  apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
  intro s hs hsp
  let : s.LiesOver p := hsp
  obtain ⟨r⟩ := (inferInstance : Nonempty (s.primesOver (𝓞 L)))
  let : r.val.IsPrime := r.property.1
  let : r.val.LiesOver s := r.property.2
  let : r.val.LiesOver p := Ideal.LiesOver.trans r.val s p
  have hd : s.ramificationIdx (𝓞 F) ∣ p.ramificationIdxIn (𝓞 K) := by
    rw [← same_index F K L p q hu,
      Ideal.ramificationIdxIn_eq_ramificationIdx p r.val (L ≃ₐ[F] L),
      Ideal.ramificationIdx_tower (R := 𝓞 F) s r.val]
    exact dvd_mul_right _ _
  apply (hc.of_dvd_left (hd.trans (index_dvd_degree F K p))).eq_one_of_dvd
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p s (M ≃ₐ[F] M)]
  exact index_dvd_degree F M p

/-- At infinity, odd degree prevents any extra real-to-complex change in K/F. -/
theorem infinite_descent (F K L : Type) [Field F] [Field K] [Field L]
    [NumberField F] [NumberField K] [NumberField L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    [IsGalois F K] [IsGalois F L] (ho : Odd (Module.finrank F K))
    (v : InfinitePlace K) (hu : InfinitePlace.IsUnramifiedIn L v) :
    InfinitePlace.IsUnramifiedIn L (v.comap (algebraMap F K)) := by
  let := IsUnramifiedAtInfinitePlaces_of_odd_finrank ho
  obtain ⟨u, hu'⟩ := InfinitePlace.comap_surjective (K := L) v
  change u.comap (algebraMap K L) = v at hu'
  have he : v.comap (algebraMap F K) = u.comap (algebraMap F L) := by
    rw [IsScalarTower.algebraMap_eq F K L, InfinitePlace.comap_comp, hu']
  rw [he, InfinitePlace.isUnramifiedIn_comap, InfinitePlace.IsUnramified,
    IsScalarTower.algebraMap_eq F K L, InfinitePlace.comap_comp, hu',
    (InfinitePlace.isUnramified F v).eq]
  simpa only [hu'] using (hu u hu').eq

theorem main : H1 → H2 → OMA.R_arxiv_2408_12441_R1.H2 := by
  intro hi ht F _ _ N
  obtain ⟨n, hn, L, fL, nL, aL, hfin, hgal, K, hK, hcop, ⟨e⟩, b, hf, hw⟩ :=
    ht F (max N 7)
  have hn7 : 7 ≤ n := by omega
  obtain ⟨φ, _, hφ⟩ := symmetric_retract K.fixingSubgroup hn7
    ((fixingSubgroupEquiv K).trans e) hi
  let M := fixedField φ.ker
  let eM : (M ≃ₐ[F] M) ≃* Equiv.Perm (Fin n) :=
    (IsGalois.normalAutEquivQuotient φ.ker).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ)
  have hdeg : Module.finrank F M = n.factorial := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr eM.toEquiv,
      Nat.card_perm, Nat.card_fin]
  have hodd : Odd (Module.finrank F K) :=
    (hcop.of_dvd_right (Nat.dvd_factorial (by decide : 0 < 2) (by omega))).odd_of_right
  have hcm : Nat.Coprime (Module.finrank F K) (Module.finrank F M) := by
    rwa [hdeg]
  have hsub : ∀ v ∈ ramifiedPlaces F M, v = b := by
    rintro (p | w) hv
    · by_contra hp
      obtain ⟨q, hq, hqp, hu⟩ := hf p hp
      exact hv (finite_descent F K L M hcm p.asIdeal q hu)
    · by_contra hne
      obtain ⟨v, hve, hvu⟩ := hw w hne
      have hiL := infinite_descent F K L hodd v hvu
      rw [hve] at hiL
      exact hv (OMA.R_arxiv_2408_12441_R1.unramified_infinity_descends F M L w hiL)
  exact ⟨n, by omega, M, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨eM⟩, fun v hv w hw => (hsub v hv).trans (hsub w hw).symm⟩

end OMA.R_arxiv_2408_12441_R1_H2_R2
