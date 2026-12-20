import OMAReductions.R_wp_dade_s_conjecture_R1_H1_R1_H3_R1

/-!
Credit: @ihor-sokoliuk. Inside the finite p-group B, the normalizer of A
strictly contains A. If B is the first subgroup in the chain not normalizing
A, this intermediate subgroup is comparable with every term. Any element
normalizing both A and B also normalizes the intermediate subgroup.
-/

namespace OMA.DadeToggle

open OMA.S_wp_dade_s_conjecture

/-- Toggle any element comparable with every element of a strict chain. -/
lemma toggle {α : Type} [PartialOrder α] (C : List α) (T : α)
    (hc : C.Pairwise (· < ·)) (cmp : ∀ v ∈ C, v ≤ T ∨ T ≤ v) :
    ∃ D : List α, D.Pairwise (· < ·) ∧
      (D.length = C.length + 1 ∨ C.length = D.length + 1) ∧
      (T ∈ D ↔ T ∉ C) ∧ ∀ v, v ≠ T → (v ∈ D ↔ v ∈ C) := by
  induction C with
  | nil =>
    refine ⟨[T], by simp, by simp, by simp, ?_⟩
    intro v ne
    simp [ne]
  | cons a l ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp hc
    by_cases eq : a = T
    · subst a
      have miss : T ∉ l := fun h => lt_irrefl _ (head T h)
      refine ⟨l, tail, by simp, by simp [miss], ?_⟩
      intro v ne
      simp [ne]
    have comp : a < T ∨ T < a := (cmp a List.mem_cons_self).imp
      (fun h => lt_of_le_of_ne h eq) (fun h => lt_of_le_of_ne h (Ne.symm eq))
    rcases comp with lt | gt
    · obtain ⟨D, pd, len, flip, same⟩ :=
        ih tail (fun v hv => cmp v (List.mem_cons_of_mem _ hv))
      have below (v) (hv : v ∈ D) : a < v := by
        by_cases vt : v = T
        · exact vt.symm ▸ lt
        · exact head v ((same _ vt).mp hv)
      refine ⟨a::D, List.pairwise_cons.mpr ⟨below, pd⟩, ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · simp [Ne.symm eq, flip]
      · intro v ne
        simp only [List.mem_cons, same v ne]
    · have below (v) (hv : v ∈ a::l) : T < v := by
        rcases List.mem_cons.mp hv with rfl|h
        · exact gt
        · exact gt.trans (head v h)
      have miss : T ∉ a::l := fun h => lt_irrefl _ (below T h)
      refine ⟨T::a::l, List.pairwise_cons.mpr ⟨below, hc⟩, by simp, ?_, ?_⟩
      · exact iff_of_true List.mem_cons_self miss
      · intro v ne
        rw [List.mem_cons]
        exact or_iff_right ne

variable {G : Type} [Group G]

lemma growth [Finite G] (p : ℕ) (hp : p.Prime) {A B : Subgroup G}
    (sub : A ≤ B) (fail : ¬ B ≤ Subgroup.normalizer A) (pb : IsPGroup p B) :
    A < B ⊓ Subgroup.normalizer A ∧ B ⊓ Subgroup.normalizer A < B := by
  have ba : ¬ B ≤ A := fun ba => fail (ba.trans A.le_normalizer)
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent B := pb.isNilpotent
  have proper : A.subgroupOf B < ⊤ :=
    lt_top_iff_ne_top.mpr (fun eq => ba (Subgroup.subgroupOf_eq_top.mp eq))
  have strict := Group.normalizerCondition_of_isNilpotent (G := B) (A.subgroupOf B) proper
  rw [← Subgroup.subgroupOf_normalizer_eq sub] at strict
  refine ⟨lt_of_le_not_ge (le_inf sub A.le_normalizer) ?_,
    lt_of_le_not_ge inf_le_left (fun h => fail (h.trans inf_le_right))⟩
  intro small
  apply strict.not_ge
  intro g hg
  exact small ⟨g.property, hg⟩

lemma joint (C : List (Subgroup G)) (X : Subgroup G) :
    X ≤ chainNormalizer C ↔ ∀ H ∈ C, X ≤ Subgroup.normalizer H := by
  induction C with
  | nil => simp [chainNormalizer]
  | cons H l ih =>
    change X ≤ Subgroup.normalizer H ⊓ chainNormalizer l ↔ _
    rw [le_inf_iff, ih, List.forall_mem_cons]

lemma normalizes_middle {X A B : Subgroup G} (xa : X ≤ Subgroup.normalizer A)
    (xb : X ≤ Subgroup.normalizer B) :
    X ≤ Subgroup.normalizer (B ⊓ Subgroup.normalizer A : Subgroup G) :=
  (le_inf xb (xa.trans (Subgroup.normalizer (A : Set G)).le_normalizer)).trans
    Subgroup.inf_normalizer_le_normalizer_inf

lemma unchanged (C D : List (Subgroup G)) (A B : Subgroup G)
    (ha : A ∈ C) (hb : B ∈ C)
    (lo : A < B ⊓ Subgroup.normalizer A) (hi : B ⊓ Subgroup.normalizer A < B)
    (same : ∀ H, H ≠ B ⊓ Subgroup.normalizer A → (H ∈ D ↔ H ∈ C)) :
    chainNormalizer D = chainNormalizer C := by
  have x := (joint C (chainNormalizer C)).mp le_rfl
  have y := (joint D (chainNormalizer D)).mp le_rfl
  apply le_antisymm
  · apply (joint C _).mpr
    intro H h
    by_cases eq : H = B ⊓ Subgroup.normalizer A
    · rw [eq]
      exact normalizes_middle (y A ((same _ lo.ne).mpr ha)) (y B ((same _ hi.ne').mpr hb))
    · exact y _ ((same _ eq).mpr h)
  · apply (joint D _).mpr
    intro H h
    by_cases eq : H = B ⊓ Subgroup.normalizer A
    · rw [eq]
      exact normalizes_middle (x A ha) (x B hb)
    · exact x _ ((same _ eq).mp h)

end OMA.DadeToggle

open OMA.S_wp_dade_s_conjecture OMA.DadeToggle

theorem OMA.solution : OMA.R_wp_dade_s_conjecture_R1_H1_R1_H3_R1.H2 := by
  intro G inst fin p hp C hc A ha B hb fail before T
  have sub : A ≤ B := by
    rcases OMA.R_wp_dade_s_conjecture_R1_H1_R1_H3_R1.compare_mem hc.1 ha hb with h|h|h
    · exact h.le
    · exact h.le
    · exact (fail (h.le.trans A.le_normalizer)).elim
  obtain ⟨lo, hi⟩ := growth p hp sub fail (hc.2 B hb).2
  have comparable : ∀ H ∈ C, H ≤ T ∨ T ≤ H := by
    intro H h
    rcases OMA.R_wp_dade_s_conjecture_R1_H1_R1_H3_R1.compare_mem hc.1 h hb with l|l|l
    · exact Or.inl (le_inf l.le (before H h l))
    · exact Or.inr (hi.le.trans l.ge)
    · exact Or.inr (hi.le.trans l.le)
  obtain ⟨D, pd, len, flip, same⟩ := toggle C T hc.1 comparable
  refine ⟨lo, hi, D, ⟨pd, ?_⟩, unchanged C D A B ha hb lo hi same, len, flip, same⟩
  intro H h
  by_cases eq : H = T
  · subst H
    exact ⟨(bot_le.trans_lt lo).ne', (hc.2 B hb).2.to_le hi.le⟩
  · exact hc.2 H ((same H eq).mp h)
