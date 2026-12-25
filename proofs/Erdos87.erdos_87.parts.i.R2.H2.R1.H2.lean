import OMAReductions.R_Erdos87_erdos_87_parts_i_R2_H2_R1

/-!
# The connected graph block bound for Erdős 87(i)

Credit: @ihor-sokoliuk

The construction also works for distinct red and blue targets.
-/

open SimpleGraph OMA.R_Erdos87_erdos_87_parts_i_R2_H2_R1

namespace RamseyBlocks

/-- A vertex label constant along edges of a connected graph is constant everywhere. -/
lemma label_eq {V α : Type} {G : SimpleGraph V} (hG : G.Connected)
    (f : V → α) (h : ∀ ⦃x y⦄, G.Adj x y → f x = f y) (x y : V) : f x = f y := by
  obtain ⟨p⟩ := hG.preconnected x y
  induction p with
  | nil => rfl
  | cons he _ ih => exact (h he).trans ih

/-- A red connected copy needs a whole block of size at least its order.
A blue copy would be colorable by the block indices. -/
lemma avoid {V W : Type} [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {b n : ℕ} (hG : G.Connected) (hH : ¬ H.Colorable b)
    (hn : n ≤ b * (Fintype.card V - 1)) :
    ∃ C : SimpleGraph (Fin n), ¬ G ⊑ C ∧ ¬ H ⊑ Cᶜ := by
  obtain ⟨e⟩ : Nonempty (Fin n ↪ Fin b × Fin (Fintype.card V - 1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  let C : SimpleGraph (Fin n) :=
    { Adj := fun x y => x ≠ y ∧ (e x).1 = (e y).1
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  refine ⟨C, ?_, ?_⟩
  · rintro ⟨f⟩
    have heq := label_eq hG (fun x => (e (f x)).1)
      (fun _ _ h => (f.toHom.map_adj h).2)
    have hinj : Function.Injective (fun x => (e (f x)).2) := by
      intro x y hxy
      exact f.injective (e.injective (Prod.ext (heq x y) hxy))
    have hl := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at hl
    have hp := Fintype.card_pos_iff.mpr hG.nonempty
    omega
  · rintro ⟨f⟩
    refine hH ⟨Coloring.mk (fun x => (e (f x)).1) ?_⟩
    intro x y hxy heq
    have h := (SimpleGraph.compl_adj C (f x) (f y)).mp (f.toHom.map_adj hxy)
    exact h.2 ⟨h.1, heq⟩

end RamseyBlocks

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_i_R2_H2_R1.H2 := by
  intro V _ G k hk hG hχ
  have hn : ¬ G.Colorable (k - 1) := by
    intro c
    have hf := c.chromaticNumber_le
    rw [hχ, Nat.cast_le] at hf
    omega
  by_contra! h
  obtain ⟨C, h₁, h₂⟩ := RamseyBlocks.avoid hG hn (Nat.le_of_lt_succ h)
  exact (Nat.sInf_mem (ramsey_nonempty G) C).elim h₁ h₂

