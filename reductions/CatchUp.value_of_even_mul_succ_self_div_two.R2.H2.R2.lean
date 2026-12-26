import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R2

-- Credit: @ihor-sokoliuk

/-! # A common two-turn invariant for the response to opening one

For @bodomain's interval defense, extend our positive-gap largest-last
idea from PR #357874 to both minimax thresholds and all gaps. At gap
zero exactly one pick passes the move. If even the total is insufficient,
no turn crosses. A single region on sets and gaps suffices for all N. -/

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2_H2_R2

open Finset CatchUp

/-- Exact minimax rules for winning and avoiding a loss. -/
def H1 : Prop :=
  let legal := fun (S : Finset ℕ) (d : ℕ) (U : Finset ℕ) =>
    U ⊆ S ∧ U.Nonempty ∧ d ≤ U.sum id ∧ (U.card = 1 ∨ U.sum id < d + U.sup id)
  ∀ (S : Finset ℕ) (s d : ℕ),
    (valueAux S s (s+d) false = .win ↔
      ∃ U, legal S d U ∧ valueAux (S \ U) (s+d) (s+U.sum id) false = .loss) ∧
    (valueAux S s (s+d) false ≠ .loss ↔
      (S = ∅ ∧ d = 0) ∨
      ∃ U, legal S d U ∧ valueAux (S \ U) (s+d) (s+U.sum id) false ≠ .win)

/-- Each crossing admits a terminal draw or a response returning
to the region. The initial reply may depend on N. -/
def H2 : Prop :=
  let legal := fun (S : Finset ℕ) (d : ℕ) (U : Finset ℕ) =>
    U ⊆ S ∧ U.Nonempty ∧ d ≤ U.sum id ∧ (U.card = 1 ∨ U.sum id < d + U.sup id)
  ∃ D : Finset ℕ → ℕ → Prop,
    (∀ S d, D S d → ∀ U, legal S d U →
      let T := S \ U
      let e := U.sum id - d
      (T = ∅ ∧ e = 0) ∨ ∃ V, legal T e V ∧ D (T \ V) (V.sum id - e)) ∧
    ∀ N : ℕ, Even (N * (N + 1) / 2) → 3 ≤ N →
      ∃ b ∈ (Icc 1 N).erase 1, D (((Icc 1 N).erase 1).erase b) (b-1)

theorem necessary (turn : H1) (defense : OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2.H2) : H2 := by
  let D := fun S d => ∃ s : ℕ, valueAux S s (s+d) false ≠ .win
  refine ⟨D, ?_, ?_⟩
  · rintro S d ⟨s,hn⟩ U hu
    let e := U.sum id - d
    have le : d ≤ U.sum id := hu.2.2.1
    have hn' : valueAux (S \ U) (s+d) (s+d+e) false ≠ .loss := by
      rw [show s+d+e = s+U.sum id by unfold e; omega]
      exact fun h => hn ((turn S s d).1.mpr ⟨U,hu,h⟩)
    rcases (turn (S \ U) (s+d) e).2.mp hn' with tie | ⟨V,hv,h⟩
    · exact Or.inl tie
    · have lv : e ≤ V.sum id := hv.2.2.1
      refine Or.inr ⟨V,hv,s+d+e,?_⟩
      change valueAux _ (s+d+e) (s+d+e+(V.sum id-e)) false ≠ .win
      rwa [show s+d+e+(V.sum id-e) = s+d+V.sum id by omega]
  · intro N he hn
    obtain ⟨b,hb,h⟩ := defense N he hn
    have low := (mem_Icc.mp (mem_of_mem_erase hb)).1
    exact ⟨b,hb,1,by rwa [show 1+(b-1) = b by omega]⟩

theorem main : H1 → H2 → OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2.H2 := by
  rintro turn ⟨D,close,start⟩
  have safe (S : Finset ℕ) (d s : ℕ) (hd : D S d) :
      valueAux S s (s+d) false ≠ .win := by
    induction S using Finset.strongInductionOn generalizing d s with
    | _ S ih =>
      intro hwin
      obtain ⟨U,hu,hlose⟩ := (turn S s d).1.mp hwin
      let T := S \ U
      let e := U.sum id - d
      have le : d ≤ U.sum id := hu.2.2.1
      have h : valueAux T (s+d) (s+d+e) false = .loss := by
        rw [show s+d+e = s+U.sum id by unfold e; omega]
        exact hlose
      refine ((turn T (s+d) e).2.mpr ?_) h
      rcases close S d hd U hu with tie | ⟨V,hv,hr⟩
      · exact Or.inl tie
      · have less : T \ V ⊂ S := by
          refine ⟨fun x hx => (mem_sdiff.mp (mem_sdiff.mp hx).1).1, ?_⟩
          intro inc
          obtain ⟨u,hu'⟩ := hu.2.1
          exact (mem_sdiff.mp (mem_sdiff.mp (inc (hu.1 hu'))).1).2 hu'
        have lv : e ≤ V.sum id := hv.2.2.1
        have hn := ih (T \ V) less (V.sum id-e) (s+d+e) hr
        rw [show s+d+e+(V.sum id-e) = s+d+V.sum id by omega] at hn
        exact Or.inr ⟨V,hv,hn⟩
  intro N he hn
  obtain ⟨b,hb,hd⟩ := start N he hn
  have low := (mem_Icc.mp (mem_of_mem_erase hb)).1
  refine ⟨b,hb,?_⟩
  simpa only [show 1+(b-1) = b by omega] using safe _ (b-1) 1 hd

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2_H2_R2
