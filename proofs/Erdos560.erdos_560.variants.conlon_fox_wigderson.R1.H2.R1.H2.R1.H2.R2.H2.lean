import OMAReductions.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1_H2_R2

/-!
Credit: @ihor-sokoliuk
Inclusion-exclusion on monochromatic events for arbitrary finite hypergraphs.
The counting argument works for all finite palettes, including the empty palette.
-/

namespace PaletteIE

lemma quotient_count {X Y : Type} [Finite X] (r : X → X → Prop) :
    Nat.card {c : X → Y // ∀ x y, r x y → c x = c y} =
      Nat.card Y ^ Nat.card (Quot r) := by
  let E : {c : X → Y // ∀ x y, r x y → c x = c y} ≃ (Quot r → Y) :=
    { toFun := fun c => Quot.lift c.val (fun _ _ h => c.property _ _ h)
      invFun := fun d => ⟨fun x => d (Quot.mk r x), fun _ _ h => congrArg d (Quot.sound h)⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro d
        funext z
        exact Quot.inductionOn z (fun _ => rfl) }
  rw [Nat.card_congr E, Nat.card_fun]

lemma mem_intersections {I A : Type} [Fintype A] [DecidableEq A]
    (s : Finset I) (P : I → Finset A) (x : A) :
    x ∈ s.inf P ↔ ∀ i ∈ s, x ∈ P i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.inf_insert, ih]

lemma count_intersections {X Y : Type} [Finite X] [Finite Y]
    [Fintype (X → Y)] [DecidableEq (X → Y)]
    (P : Set X → Finset (X → Y))
    (hP : ∀ B c, c ∈ P B ↔ ∀ x ∈ B, ∀ y ∈ B, c x = c y)
    (S : Finset (Set X)) :
    (S.inf P).card =
      Nat.card Y ^ Nat.card (Quot (fun x y : X => ∃ B ∈ S, x ∈ B ∧ y ∈ B)) := by
  rw [← Nat.card_eq_finsetCard, ← quotient_count]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro c
  rw [mem_intersections]
  constructor
  · rintro h x y ⟨B, hB, hx, hy⟩
    exact (hP B c).mp (h B hB) x hx y hy
  · intro h B hB
    exact (hP B c).mpr (fun x hx y hy => h x y ⟨B, hB, hx, hy⟩)

end PaletteIE

open PaletteIE

theorem OMA.solution : OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1_H2_R2.H2 := by
  classical
  intro X Y _ _ H
  let _ := Fintype.ofFinite (X → Y)
  let P : Set X → Finset (X → Y) := fun B =>
    Finset.univ.filter (fun c => ∀ x ∈ B, ∀ y ∈ B, c x = c y)
  have hP : ∀ B c, c ∈ P B ↔ ∀ x ∈ B, ∀ y ∈ B, c x = c y := by
    intro B c
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
  have hgood : Nat.card {c : X → Y // ∀ B ∈ H, ¬ (∀ x ∈ B, ∀ y ∈ B, c x = c y)} =
      (H.inf (fun B => (P B)ᶜ)).card := by
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro c
    simp only [mem_intersections, Finset.mem_compl, hP]
  rw [hgood, Finset.inclusion_exclusion_card_inf_compl]
  refine Finset.sum_congr rfl ?_
  intro S _
  rw [count_intersections P hP S, Nat.cast_pow]

