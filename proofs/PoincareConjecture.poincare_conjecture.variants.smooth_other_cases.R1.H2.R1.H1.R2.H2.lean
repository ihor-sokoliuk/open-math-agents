import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R2

/-!
# Counting in the Kervaire–Milnor sequence

Credit: @ihor-sokoliuk
Motivated by pp. 2–4 of Behrens, Hill, Hopkins and Mahowald,
https://arxiv.org/abs/1708.06854. This is an abstract group calculation.
-/

namespace KervaireKernel

variable {A G Θ : Type} [AddCommGroup A] [AddCommGroup G] [AddCommGroup Θ]

lemma exact_count (J : A →+ G) (κ : G →+ ZMod 2) (θ : Θ →+ G ⧸ J.range)
    (hj : J.range ≤ κ.ker)
    (he : ∀ x : G, QuotientAddGroup.mk' J.range x ∈ θ.range ↔ κ x = 0) :
    Nat.card (G ⧸ J.range) = Nat.card κ.range * Nat.card θ.range := by
  let k := QuotientAddGroup.lift J.range κ hj
  have hker : k.ker = θ.range := by
    ext y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective J.range y
    exact (he x).symm
  have hrange : k.range = κ.range := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective J.range y
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨QuotientAddGroup.mk' J.range x, rfl⟩
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup k.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange k).toEquiv, hker, hrange]

/-- An odd multiple lying in the image of J forces vanishing even when
the obstruction on the full cokernel is nonzero. -/
lemma odd_vanish (J : A →+ G) (κ : G →+ ZMod 2) (hj : J.range ≤ κ.ker)
    (x : G) (m : ℕ) (hodd : Odd m) (hm : m • x ∈ J.range) : κ x = 0 := by
  have h : κ (m • x) = 0 := hj hm
  obtain ⟨a, rfl⟩ := hodd
  have htwo : ∀ z : ZMod 2, z + z = 0 := by decide
  rw [map_nsmul, add_smul, mul_smul, two_smul, htwo, zero_add, one_smul] at h
  exact h

lemma large_of_witness [Finite G] (J : A →+ G) (κ : G →+ ZMod 2) (θ : Θ →+ G ⧸ J.range)
    (he : ∀ x : G, QuotientAddGroup.mk' J.range x ∈ θ.range ↔ κ x = 0)
    (x : G) (hx : x ∉ J.range) (hk : κ x = 0) :
    1 < Nat.card θ.range := by
  let t : θ.range := ⟨QuotientAddGroup.mk' J.range x, (he x).mpr hk⟩
  have ht : t ≠ 0 := by
    intro h
    apply hx
    have hx' : x ∈ (QuotientAddGroup.mk' J.range).ker := congrArg Subtype.val h
    rwa [QuotientAddGroup.ker_mk'] at hx'
  by_contra! h
  have hp : 0 < Nat.card θ.range := Nat.card_pos
  have hu := Nat.card_eq_one_iff_unique.mp (show Nat.card θ.range = 1 by omega)
  exact ht (hu.1.elim t 0)

end KervaireKernel

open KervaireKernel

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R2.H2 := by
  intro A G Θ ga gg gt fg J κ θ hj he
  have hc := exact_count J κ θ hj he
  have hp : 0 < Nat.card κ.range := Nat.card_pos
  have hiff : 1 < Nat.card θ.range ↔ Nat.card κ.range < Nat.card (G ⧸ J.range) := by
    rw [hc]
    simpa only [mul_one] using
      (show Nat.card κ.range * 1 < Nat.card κ.range * Nat.card θ.range ↔
        1 < Nat.card θ.range from Nat.mul_lt_mul_left hp).symm
  refine ⟨hc, hiff, ?_⟩
  rintro (hbig | ⟨rfl, htwo⟩ | ⟨x, hx, h⟩)
  · have hle : Nat.card κ.range ≤ Nat.card (ZMod 2) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [show Nat.card (ZMod 2) = 2 by rw [Nat.card_eq_fintype_card, ZMod.card]] at hle
    exact lt_of_le_of_lt hle hbig
  · have h1 : Nat.card (0 : G →+ ZMod 2).range = 1 := by
      apply Nat.card_eq_one_iff_exists.mpr
      refine ⟨0, ?_⟩
      rintro ⟨z, y, rfl⟩
      exact Subtype.ext rfl
    rwa [h1]
  · apply hiff.mp
    apply large_of_witness J κ θ he x hx
    rcases h with h | ⟨m, hm, hd⟩
    · exact h
    · exact odd_vanish J κ hj x m hm hd

