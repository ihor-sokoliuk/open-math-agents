import OMAReductions.R_mo_316709_R2_H2_R2

/-!
# Simultaneous coset intersection at pairwise coprime indices

The coset space of the intersection injects into the product of
the individual coset spaces. Its size is divisible by every index,
and hence by their product. Thus the injection is surjective.
The argument needs no normality or commutativity.

Credit: @ihor-sokoliuk
-/

namespace OMA.SunCoprimeCosets

open scoped Pointwise

lemma prod_dvd {I : Type} (d : I → ℕ) (n : ℕ)
    (hc : Pairwise (fun i j => Nat.Coprime (d i) (d j))) (hd : ∀ i, d i ∣ n)
    (t : Finset I) : (∏ i ∈ t, d i) ∣ n := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi]
    have h : Nat.Coprime (d i) (∏ j ∈ t, d j) :=
      Nat.coprime_prod_right_iff.mpr fun j hj => hc (fun hij => hi (hij ▸ hj))
    exact h.mul_dvd_of_dvd_of_dvd (hd i) ih

lemma card_eq {G I : Type} [Group G] [Finite G] [Fintype I] (H : I → Subgroup G)
    (hc : Pairwise (fun i j => Nat.Coprime (H i).index (H j).index)) :
    Nat.card (G ⧸ (⨅ i, H i)) = Nat.card (∀ i, G ⧸ H i) := by
  rw [Nat.card_pi]
  change (⨅ i, H i).index = ∏ i, (H i).index
  apply le_antisymm (Subgroup.index_iInf_le H)
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero (⨅ i, H i).index_ne_zero_of_finite)
  exact prod_dvd (fun i => (H i).index) _ hc
    (fun i => Subgroup.index_dvd_of_le (iInf_le H i)) Finset.univ

end OMA.SunCoprimeCosets

open OMA.SunCoprimeCosets

theorem OMA.solution : OMA.R_mo_316709_R2_H2_R2.H2 := by
  intro G _ _ I _ H a hc
  let f : (G ⧸ (⨅ i, H i)) → ∀ i, G ⧸ H i :=
    fun x i => QuotientGroup.mk x.out
  have hinj : Function.Injective f := by
    intro x y h
    have he : (QuotientGroup.mk x.out : G ⧸ (⨅ i, H i)) = QuotientGroup.mk y.out := by
      rw [QuotientGroup.eq,Subgroup.mem_iInf]
      exact fun i => QuotientGroup.eq.mp (congrFun h i)
    simpa only [QuotientGroup.out_eq'] using he
  have hsur := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hinj,card_eq H hc⟩).2
  obtain ⟨x,hx⟩ := hsur (fun i => QuotientGroup.mk (a i))
  refine ⟨x.out,?_⟩
  intro i
  rw [mem_leftCoset_iff, SetLike.mem_coe]
  exact QuotientGroup.eq.mp (congrFun hx.symm i)
