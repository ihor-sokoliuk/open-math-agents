import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R4

-- Credit: @ihor-sokoliuk

/-! # Canonical whole turns for the bounded opening replies -/

open CatchUp

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4_H2_R2

/-- Any non-losing turn at a positive deficit can be played in increasing
order, with its largest counter last. Equality passes the turn immediately. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (d : ℕ), 0 < d →
    (valueAux S 0 d false ≠ .loss ↔
      ∃ T : Finset ℕ, T ⊆ S ∧ T.sum id < d ∧
        ∃ x ∈ S \ T, (∀ y ∈ T, y < x) ∧ d ≤ T.sum id + x ∧
          valueAux (S \ insert x T) 0 (T.sum id + x - d) false ≠ .win)

/-- Fixed preliminary menu, followed by one larger crossing counter.
Only the opponent's value at the next turn boundary needs testing. -/
def H2 : Prop :=
  let menu := ({∅, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {1,3}, {1,4}, {2,3}, {3,4}} :
      Finset (Finset ℕ))
  ∀ N : ℕ, 4 ≤ N → Even (N * (N + 1) / 2) →
    ∀ b ≤ N, ∀ (S : Finset ℕ) (d : ℕ),
      ((2 ≤ b ∧ b ≤ 7 ∧ S = ((Finset.Icc 1 N).erase 1).erase b ∧ d = b - 1) ∨
       (3 ≤ b ∧ b ≤ 8 ∧ S = ((Finset.Icc 1 N).erase 2).erase b ∧ d = b - 2) ∨
       (3 ≤ b ∧ b ≤ 9 ∧ S = (((Finset.Icc 1 N).erase 2).erase 1).erase b ∧ d = b - 1)) →
      ∃ T ∈ menu, T ⊆ S ∧ T.sum id < d ∧
        ∃ x ∈ S \ T, (∀ y ∈ T, y < x) ∧ d ≤ T.sum id + x ∧
          valueAux (S \ insert x T) 0 (T.sum id + x - d) false ≠ .win

lemma menu_check :
    ∀ T ∈ (Finset.Icc 1 7).powerset,
      ((T.sum id < 6 ∧ (1 ∉ T ∨ 2 ∉ T)) ∨ (T.sum id < 8 ∧ 1 ∉ T ∧ 2 ∉ T)) →
      T ∈ ({∅, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {1,3}, {1,4}, {2,3}, {3,4}} :
      Finset (Finset ℕ)) := by
  decide +kernel

/-- Every family excludes a small counter. The larger deficit cap in
the third family is paired with exclusion of both 1 and 2. -/
lemma menu_of_family {N b d : ℕ} {S T : Finset ℕ}
    (h : (2 ≤ b ∧ b ≤ 7 ∧ S = ((Finset.Icc 1 N).erase 1).erase b ∧ d = b - 1) ∨
       (3 ≤ b ∧ b ≤ 8 ∧ S = ((Finset.Icc 1 N).erase 2).erase b ∧ d = b - 2) ∨
       (3 ≤ b ∧ b ≤ 9 ∧ S = (((Finset.Icc 1 N).erase 2).erase 1).erase b ∧ d = b - 1))
    (hT : T ⊆ S) (ht : T.sum id < d) :
    T ∈ ({∅, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {1,3}, {1,4}, {2,3}, {3,4}} :
      Finset (Finset ℕ)) := by
  have hd : d ≤ 8 := by rcases h with h | h | h <;> omega
  apply menu_check
  · apply Finset.mem_powerset.mpr
    intro y hy
    have hle : y ≤ T.sum id :=
      Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le i) hy
    have hmem := hT hy
    rcases h with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
      simp only [Finset.mem_erase, Finset.mem_Icc] at hmem ⊢ <;> omega
  · rcases h with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
    · exact Or.inl ⟨by omega, Or.inl (fun h => by simpa using hT h)⟩
    · exact Or.inl ⟨by omega, Or.inr (fun h => by simpa using hT h)⟩
    · exact Or.inr ⟨by omega, (fun h => by simpa using hT h),
        (fun h => by simpa using hT h)⟩

lemma necessary (turn : H1) (replies : OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4.H2) : H2 := by
  intro N hN hp b hb S d h
  obtain ⟨h₁, h₂, h₃⟩ := replies N hN hp
  have hn : valueAux S 0 d false ≠ .loss := by
    rcases h with ⟨hlo, hhi, rfl, rfl⟩ | ⟨hlo, hhi, rfl, rfl⟩ | ⟨hlo, hhi, rfl, rfl⟩
    · exact h₁ b hlo hhi hb
    · exact h₂ b hlo hhi hb
    · exact h₃ b hlo hhi hb
  have hd : 0 < d := by rcases h with h | h | h <;> omega
  obtain ⟨T, hT, ht, hx⟩ := (turn S d hd).mp hn
  exact ⟨T, menu_of_family h hT ht, hT, ht, hx⟩

theorem main : H1 → H2 → OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4.H2 := by
  intro turn menu N hN hp
  have use_turn (b : ℕ) (hb : b ≤ N) (S : Finset ℕ) (d : ℕ)
      (h : (2 ≤ b ∧ b ≤ 7 ∧ S = ((Finset.Icc 1 N).erase 1).erase b ∧ d = b - 1) ∨
       (3 ≤ b ∧ b ≤ 8 ∧ S = ((Finset.Icc 1 N).erase 2).erase b ∧ d = b - 2) ∨
       (3 ≤ b ∧ b ≤ 9 ∧ S = (((Finset.Icc 1 N).erase 2).erase 1).erase b ∧ d = b - 1)) :
      valueAux S 0 d false ≠ .loss := by
    have hd : 0 < d := by rcases h with h | h | h <;> omega
    obtain ⟨T, _, hw⟩ := menu N hN hp b hb S d h
    exact (turn S d hd).mpr ⟨T, hw⟩
  refine ⟨?_, ?_, ?_⟩
  · intro b hlo hhi hb
    exact use_turn b hb _ _ (Or.inl ⟨hlo, hhi, rfl, rfl⟩)
  · intro b hlo hhi hb
    exact use_turn b hb _ _ (Or.inr (Or.inl ⟨hlo, hhi, rfl, rfl⟩))
  · intro b hlo hhi hb
    exact use_turn b hb _ _ (Or.inr (Or.inr ⟨hlo, hhi, rfl, rfl⟩))

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4_H2_R2
