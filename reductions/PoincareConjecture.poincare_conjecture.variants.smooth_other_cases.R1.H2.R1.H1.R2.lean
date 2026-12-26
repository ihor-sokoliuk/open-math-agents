import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1

/-!
# Kervaire kernel and smooth types in the finite even range

Credit: @ihor-sokoliuk
Parent: https://github.com/lefttosolve2/open-math-agents/pull/52068
Reference: Behrens, Hill, Hopkins and Mahowald, https://arxiv.org/abs/1708.06854,
pp. 2–4, Theorem 1.2 and Corollary 1.3. The exact sequence of Kervaire and
Milnor motivates the algebraic model. The geometric realization and the
stable-stem information are still required in H1.

The map θ records the stable class of an oriented homotopy sphere modulo J.
Forgetting the orientation identifies opposite signs. We bound the size of
the image of θ using any list of representatives up to diffeomorphism.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R2

open PoincareConjecture
open scoped Manifold ContDiff EuclideanGeometry ContinuousMap

/-- The remaining geometric and stable-stem inputs in a common model.
The last alternative admits representatives as in Theorem 1.2 directly.
The family need only detect the stable invariant up to orientation. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n < 140 → n % 2 = 0 → n ≠ 6 → n ≠ 12 → n ≠ 56 →
  ∃ (A G Θ : Type) (_ : AddCommGroup A) (_ : AddCommGroup G) (_ : AddCommGroup Θ)
    (_ : Finite G) (J : A →+ G) (κ : G →+ ZMod 2) (θ : Θ →+ G ⧸ J.range)
    (M : Θ → Type) (_ : ∀ i, TopologicalSpace (M i)) (_ : ∀ i, T2Space (M i))
    (_ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i))
    (_ : ∀ i, IsManifold (𝓡 n) ∞ (M i)),
    J.range ≤ κ.ker ∧
    (∀ x : G, QuotientAddGroup.mk' J.range x ∈ θ.range ↔ κ x = 0) ∧
    (2 < Nat.card (G ⧸ J.range) ∨
      (κ = 0 ∧ 1 < Nat.card (G ⧸ J.range)) ∨
      ∃ x : G, x ∉ J.range ∧
        (κ x = 0 ∨ ∃ m : ℕ, Odd m ∧ m • x ∈ J.range)) ∧
    (∀ i, Nonempty (M i ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ∧
    (∀ i j, Nonempty (M i ≃ₘ⟮𝓡 n, 𝓡 n⟯ M j) → θ i = θ j ∨ θ i = -θ j)

/-- Exact counting at the cokernel, including the two-element boundary. -/
def H2 : Prop :=
  ∀ (A G Θ : Type) [AddCommGroup A] [AddCommGroup G] [AddCommGroup Θ]
    [Finite G] (J : A →+ G) (κ : G →+ ZMod 2) (θ : Θ →+ G ⧸ J.range),
    J.range ≤ κ.ker →
    (∀ x : G, QuotientAddGroup.mk' J.range x ∈ θ.range ↔ κ x = 0) →
    Nat.card (G ⧸ J.range) = Nat.card κ.range * Nat.card θ.range ∧
    (1 < Nat.card θ.range ↔ Nat.card κ.range < Nat.card (G ⧸ J.range)) ∧
    ((2 < Nat.card (G ⧸ J.range) ∨
      (κ = 0 ∧ 1 < Nat.card (G ⧸ J.range)) ∨
      ∃ x : G, x ∉ J.range ∧
        (κ x = 0 ∨ ∃ m : ℕ, Odd m ∧ m • x ∈ J.range)) →
      Nat.card κ.range < Nat.card (G ⧸ J.range))

/-- A sign cover has to count every element killed by two twice, once
among the positive representatives and once among the negative ones. -/
lemma signed_cover_bound {C ι : Type} [AddCommGroup C] [Finite C] [Finite ι] (r : ι → C)
    (h : ∀ t : C, ∃ i, t = r i ∨ t = -r i) :
    Nat.card C + Nat.card {t : C // t = -t} ≤ 2 * Nat.card ι := by
  let P := Set.range r
  let N := Set.range (fun i => -r i)
  have hun : P ∪ N = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨i, hi | hi⟩ := h t
    · exact Or.inl ⟨i, hi.symm⟩
    · exact Or.inr ⟨i, hi.symm⟩
  have hinter : {t : C | t = -t} ⊆ P ∩ N := by
    intro t ht
    change t = -t at ht
    obtain ⟨i, hi⟩ := h t
    have he : t = r i := hi.elim id (fun e => by rw [ht, e, neg_neg])
    exact ⟨⟨i, he.symm⟩, ⟨i, (ht.trans (congrArg Neg.neg he)).symm⟩⟩
  have hr (f : ι → C) : (Set.range f).ncard ≤ Nat.card ι := by
    rw [← Set.image_univ, ← Set.ncard_univ]
    exact Set.ncard_image_le
  calc
    _ ≤ (P ∪ N).ncard + (P ∩ N).ncard := by
      rw [hun, Set.ncard_univ]
      exact Nat.add_le_add_left (Set.ncard_mono hinter) _
    _ = P.ncard + N.ncard := Set.ncard_union_add_ncard_inter P N
    _ ≤ _ := by rw [two_mul]; exact Nat.add_le_add (hr r) (hr (fun i => -r i))

/-- A finite collection of smooth representatives for the entire family
must count the stable values, with an extra contribution from two-torsion. -/
lemma smooth_cover_bound {n : ℕ} {Θ C ι : Type} [AddCommGroup Θ] [AddCommGroup C]
    [Finite C] [Finite ι] (θ : Θ →+ C) (M : Θ → Type) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
    (det : ∀ i j, Nonempty (M i ≃ₘ⟮𝓡 n, 𝓡 n⟯ M j) → θ i = θ j ∨ θ i = -θ j)
    (r : ι → Θ)
    (cover : ∀ t, ∃ j, Nonempty (M t ≃ₘ⟮𝓡 n, 𝓡 n⟯ M (r j))) :
    Nat.card θ.range + Nat.card {t : θ.range // t = -t} ≤ 2 * Nat.card ι := by
  apply signed_cover_bound (fun j => θ.rangeRestrict (r j))
  rintro ⟨x, t, rfl⟩
  obtain ⟨j, hj⟩ := cover t
  refine ⟨j, ?_⟩
  rcases det t (r j) hj with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1.H1 := by
  intro models count n hlo hhi hev h6 h12 h56 hs
  obtain ⟨A, G, Θ, ga, gg, gt, fg, J, κ, θ, M, top, sep, charts, smooth,
    hj, hex, hstem, hom, det⟩ := models n hlo hhi hev h6 h12 h56
  obtain ⟨_, bridge, witness⟩ := count A G Θ J κ θ hj hex
  have hlarge := bridge.mpr (witness hstem)
  have cover : ∀ t : Θ, ∃ j : Unit,
      Nonempty (M t ≃ₘ⟮𝓡 n, 𝓡 n⟯ M ((fun _ : Unit => (0 : Θ)) j)) := by
    intro t
    obtain ⟨ht⟩ := hom t
    obtain ⟨hz⟩ := hom 0
    obtain ⟨dt⟩ := hs (M t) ht
    obtain ⟨dz⟩ := hs (M 0) hz
    exact ⟨(), ⟨dt.trans dz.symm⟩⟩
  have hsmall := smooth_cover_bound (n := n) θ M det (fun _ : Unit => 0) cover
  simp only [Nat.card_unique, mul_one] at hsmall
  have hz : 0 < Nat.card {t : θ.range // t = -t} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨0, (neg_zero : -(0 : θ.range) = 0).symm⟩⟩, inferInstance⟩
  omega

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R2

