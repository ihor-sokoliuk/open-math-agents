import OMAReductions.R_graham_haggkvist_conjecture_R1_H1_R2

/-!
# Repair of a finite assignment by exchanges

Credit: @ihor-sokoliuk

After each transposition every bad assignment which remains is still a
fixed point. This is why row and column bounds only at original defects
are enough. The chosen bad index lies in both forbidden sets, giving a
strict inequality for the union even when the degree bound is tight.
-/

namespace PendantExchange

open scoped Classical

lemma partner {S V : Type} [Finite S] (b : S → V) (bad : S → S → Prop)
    (σ : Equiv.Perm S) (base : ∀ s, b (σ s) = b s)
    (s : S) (fixed : σ s = s) (collision : bad s s)
    (sum : {t | b t = b s ∧ bad s t}.ncard + {t | b t = b s ∧ bad t s}.ncard ≤
      {t | b t = b s}.ncard) :
    ∃ t, b t = b s ∧ ¬ bad s (σ t) ∧ ¬ bad t s := by
  let B := {t | b t = b s}
  let R := {t | b t = b s ∧ bad s (σ t)}
  let C := {t | b t = b s ∧ bad t s}
  have row : R.ncard ≤ {t | b t = b s ∧ bad s t}.ncard := by
    rw [← Set.ncard_image_of_injective R σ.injective]
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(base t).trans ht.1,ht.2⟩
  have pos : 0 < (R ∩ C).ncard := (Set.ncard_pos (Set.toFinite _)).mpr
    ⟨s,⟨rfl,by rwa [fixed]⟩,rfl,collision⟩
  have size : (R ∪ C).ncard < B.ncard := by
    change _ + C.ncard ≤ B.ncard at sum
    have add := Set.ncard_union_add_ncard_inter R C
    omega
  by_contra! none
  have sub : B ⊆ R ∪ C := by
    intro t ht
    by_cases h : bad s (σ t)
    · exact Or.inl ⟨ht,h⟩
    · exact Or.inr ⟨ht,none t ht h⟩
  exact size.not_ge (Set.ncard_le_ncard sub)

lemma repair {S V : Type} [Finite S] (b : S → V) (bad : S → S → Prop)
    (bound : ∀ s, bad s s →
      {t | b t = b s ∧ bad s t}.ncard + {t | b t = b s ∧ bad t s}.ncard ≤
        {t | b t = b s}.ncard) (U : Finset S) :
    ∃ σ : Equiv.Perm S, (∀ s, b (σ s) = b s) ∧
      (∀ s, bad s (σ s) → σ s = s) ∧ ∀ s ∈ U, ¬ bad s (σ s) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨Equiv.refl S,fun _ => rfl,fun _ _ => rfl,by simp⟩
  | @insert s U _ ih =>
    obtain ⟨σ,base,origin,good⟩ := ih
    by_cases h : bad s (σ s)
    · have fixed := origin s h
      rw [fixed] at h
      obtain ⟨t,ht,ok,ok'⟩ := partner b bad σ base s fixed h (bound s h)
      let τ := (Equiv.swap s t).trans σ
      have es : τ s = σ t := by simp [τ]
      have et : τ t = s := by simp [τ,fixed]
      have rest (j : S) (js : j ≠ s) (jt : j ≠ t) : τ j = σ j := by
        simp [τ,Equiv.swap_apply_of_ne_of_ne js jt]
      have safe (j : S) (hj : bad j (τ j)) : j ≠ s ∧ j ≠ t := by
        constructor
        · rintro rfl
          exact ok (es ▸ hj)
        · rintro rfl
          exact ok' (et ▸ hj)
      refine ⟨τ,?_,?_,?_⟩
      · intro j
        by_cases js : j = s
        · rw [js,es,base,ht]
        by_cases jt : j = t
        · rw [jt,et,ht]
        rw [rest j js jt,base]
      · intro j hj
        obtain ⟨js,jt⟩ := safe j hj
        rw [rest j js jt] at hj ⊢
        exact origin j hj
      · intro j hj fail
        obtain ⟨js,jt⟩ := safe j fail
        rw [rest j js jt] at fail
        exact good j ((Finset.mem_insert.mp hj).resolve_left js) fail
    · exact ⟨σ,base,origin,fun j hj => by
        rcases Finset.mem_insert.mp hj with rfl|mem
        · exact h
        · exact good j mem⟩

end PendantExchange

theorem OMA.solution : OMA.R_graham_haggkvist_conjecture_R1_H1_R2.H2 := by
  intro S V inst b bad bound
  let _ := Fintype.ofFinite S
  obtain ⟨σ,base,_,safe⟩ := PendantExchange.repair b bad bound Finset.univ
  exact ⟨σ,fun i => ⟨base i,safe i (Finset.mem_univ i)⟩⟩
