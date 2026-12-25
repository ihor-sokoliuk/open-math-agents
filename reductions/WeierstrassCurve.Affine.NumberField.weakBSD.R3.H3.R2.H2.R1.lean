import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2

-- Credit: @ihor-sokoliuk

/-! # The prime-tail obstruction to a gap in torsion

The failure of the gap at a fixed B means that a whole direct sum of
prime-order cyclic groups embeds. This uses only additive group theory.
The remaining arithmetic question concerns groups with unbounded torsion
exponent. There is no finiteness assertion about them. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2_H2_R1

/-- Independent cyclic summands of pairwise coprime orders. -/
def H1 : Prop :=
  ∀ (ι : Type) (n : ι → ℕ) (A : Type) [AddCommGroup A],
    (∀ i j, i ≠ j → Nat.Coprime (n i) (n j)) →
    (∀ i, ∃ x : A, addOrderOf x = n i) →
    ∃ F : (DirectSum ι (fun i => ZMod (n i))) →+ A, Function.Injective F

/-- Exclude this particular subgroup in the unbounded torsion case. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (∀ m : ℕ, 0 < m → ∃ x : E.tateShafarevich,
      (∃ k : ℕ, 0 < k ∧ k • x = 0) ∧ m • x ≠ 0) →
    ∀ B : ℕ, ¬ ∃ F : (DirectSum {p : ℕ // B < p ∧ p.Prime} (fun p => ZMod p.val)) →+
      E.tateShafarevich, Function.Injective F

variable (A : Type) [AddCommGroup A]

/-- Each coordinate independently obstructs injectivity of multiplication by p. -/
lemma embedded_torsion {B : ℕ}
    {F : (DirectSum {p : ℕ // B < p ∧ p.Prime} (fun p => ZMod p.val)) →+ A}
    (hF : Function.Injective F) {p : ℕ} (hB : B < p) (hp : p.Prime) :
    ∃ x : A, p • x = 0 ∧ x ≠ 0 := by
  let i : {p : ℕ // B < p ∧ p.Prime} := ⟨p, hB, hp⟩
  let β := fun j : {p : ℕ // B < p ∧ p.Prime} => ZMod j.val
  let f : ZMod p →+ A := F.comp (DirectSum.of β i)
  have hf : Function.Injective f := hF.comp (DirectSum.of_injective (β := β) i)
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨f 1, ?_, fun h => one_ne_zero (hf (h.trans (map_zero f).symm))⟩
  rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

/-- Equivalence at each fixed bound B, before quantifying over bounds. -/
lemma gap_iff (independent : H1) (B : ℕ) :
    (∃ p : ℕ, B < p ∧ p.Prime ∧ ∀ x : A, p • x = 0 → x = 0) ↔
      ¬ ∃ F : (DirectSum {p : ℕ // B < p ∧ p.Prime} (fun p => ZMod p.val)) →+ A,
        Function.Injective F := by
  constructor
  · rintro ⟨p, hB, hp, clean⟩ ⟨F, hF⟩
    obtain ⟨x, hx, hne⟩ := embedded_torsion A hF hB hp
    exact hne (clean x hx)
  · intro no
    by_contra! bad
    apply no
    apply independent {p : ℕ // B < p ∧ p.Prime} (fun p => p.val) A
    · intro i j h
      exact (Nat.coprime_primes i.property.2 j.property.2).mpr (fun e => h (Subtype.ext e))
    · intro i
      let : Fact i.val.Prime := ⟨i.property.2⟩
      obtain ⟨x, hx, hne⟩ := bad i.val i.property.1 i.property.2
      exact ⟨x, addOrderOf_eq_prime hx hne⟩

/-- A single embedded tail forces unbounded orders, even when the
ambient group is not assumed torsion. -/
lemma unbounded {B : ℕ}
    {F : (DirectSum {p : ℕ // B < p ∧ p.Prime} (fun p => ZMod p.val)) →+ A}
    (hF : Function.Injective F) (m : ℕ) (hm : 0 < m) :
    ∃ x : A, (∃ k : ℕ, 0 < k ∧ k • x = 0) ∧ m • x ≠ 0 := by
  obtain ⟨p, hbig, hp⟩ := Nat.exists_infinite_primes (max B m + 1)
  obtain ⟨x, hx, hne⟩ := embedded_torsion A hF (by omega : B < p) hp
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨x, ⟨p, hp.pos, hx⟩, ?_⟩
  rw [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_eq_prime hx hne]
  exact Nat.not_dvd_of_pos_of_lt hm (by omega)

/-- With a torsion annihilator m, every prime larger than m works. -/
lemma bounded_gap {m : ℕ} (hm : 0 < m)
    (ann : ∀ x : A, (∃ k : ℕ, 0 < k ∧ k • x = 0) → m • x = 0)
    {p : ℕ} (hmp : m < p) (hp : p.Prime) (x : A) (hx : p • x = 0) : x = 0 := by
  by_contra hne
  let : Fact p.Prime := ⟨hp⟩
  have h := ann x ⟨p, hp.pos, hx⟩
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_eq_prime hx hne] at h
  exact Nat.not_dvd_of_pos_of_lt hm hmp h

lemma finite_gap [Finite A] (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∀ x : A, p • x = 0 → x = 0 := by
  obtain ⟨p, hbig, hp⟩ := Nat.exists_infinite_primes (max B (Nat.card A) + 1)
  refine ⟨p, by omega, hp, bounded_gap A (m := Nat.card A) Nat.card_pos ?_ (by omega) hp⟩
  intro x _
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard x)

/-- The excluded subgroup is genuinely infinite. -/
lemma infinite_tail (B : ℕ) :
    Infinite (DirectSum {p : ℕ // B < p ∧ p.Prime} (fun p => ZMod p.val)) := by
  let S := (DirectSum {p : ℕ // B < p ∧ p.Prime} (fun p => ZMod p.val))
  apply not_finite_iff_infinite.mp
  intro h
  let : Finite S := h
  obtain ⟨p, hB, hp, clean⟩ := finite_gap S B
  obtain ⟨x, hx, hne⟩ := embedded_torsion S (F := AddMonoidHom.id S)
    (fun _ _ e => e) hB hp
  exact hne (clean x hx)

theorem necessary (gaps : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2.H2) : H2 := by
  intro K _ _ _ E _ _ B
  rintro ⟨F, hF⟩
  obtain ⟨p, hB, hp, clean⟩ := gaps K E B
  obtain ⟨x, hx, hne⟩ := embedded_torsion E.tateShafarevich hF hB hp
  exact hne (clean x hx)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2.H2 := by
  intro independent exclude K _ _ _ E _ B
  apply (gap_iff E.tateShafarevich independent B).mpr
  rintro ⟨F, hF⟩
  exact exclude K E (unbounded E.tateShafarevich hF) B ⟨F, hF⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2_H2_R1
