import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1_H2_R1_H2_R1

/-!
# Exact ranks in a finite subset under a uniformly chosen order

Credit: @ihor-sokoliuk
-/

open Finset

namespace ForestOrder

lemma initial_count {V : Type} [DecidableEq V] {n : ℕ}
    (S : Finset V) (e : V ≃ Fin n) (k : ℕ) :
    (S.filter fun v => (S.filter fun u => e u ≤ e v).card ≤ k).card =
      min k S.card := by
  let B := S.filter fun v => (S.filter fun u => e u ≤ e v).card ≤ k
  change B.card = min k S.card
  apply le_antisymm
  · apply le_min _ (card_le_card (filter_subset _ _))
    rcases B.eq_empty_or_nonempty with he|hne
    · change B.card ≤ k
      simp [he]
    obtain ⟨v,hv,hm⟩ := B.exists_max_image e hne
    apply le_trans _ (mem_filter.mp hv).2
    exact card_le_card fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,hm u hu⟩
  · by_cases h : S ⊆ B
    · exact (min_le_right _ _).trans (card_le_card h)
    obtain ⟨x,hx,hb⟩ := not_subset.mp h
    obtain ⟨v,hv,hm⟩ := (S \ B).exists_min_image e ⟨x,mem_sdiff.mpr ⟨hx,hb⟩⟩
    obtain ⟨hvs,hvb⟩ := mem_sdiff.mp hv
    have rank : k < (S.filter fun u => e u ≤ e v).card :=
      lt_of_not_ge fun le => hvb (mem_filter.mpr ⟨hvs,le⟩)
    have hs : (S.filter fun u => e u ≤ e v) ⊆ insert v B := by
      intro u hu
      obtain ⟨hus,hlt⟩ := mem_filter.mp hu
      by_cases hu' : u ∈ B
      · exact mem_insert_of_mem hu'
      · have eq := e.injective (le_antisymm hlt (hm u (mem_sdiff.mpr ⟨hus,hu'⟩)))
        exact mem_insert.mpr (.inl eq)
    have le := rank.trans_le (card_le_card hs)
    rw [card_insert_of_notMem hvb] at le
    exact (min_le_left _ _).trans (Nat.le_of_lt_succ le)

/-- Swapping two elements of S permutes the ambient orders and preserves
the position within S. -/
lemma same_frequency {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (v w : V) (hv : v ∈ S) (hw : w ∈ S) (k : ℕ) :
    (∑ e : V ≃ Fin (Fintype.card V),
      if (S.filter fun u => e u ≤ e v).card ≤ k then (1:ℚ) else 0) =
    (∑ e : V ≃ Fin (Fintype.card V),
      if (S.filter fun u => e u ≤ e w).card ≤ k then (1:ℚ) else 0) := by
  let s := Equiv.swap v w
  let E := Equiv.equivCongr s (Equiv.refl (Fin (Fintype.card V)))
  have mem (x : V) : x ∈ S ↔ s x ∈ S := by
    unfold s
    rw [Equiv.swap_apply_def]
    split
    · subst x; simp [hv,hw]
    · split
      · subst x; simp [hv,hw]
      · rfl
  refine Eq.trans ?_ (Equiv.sum_comp E
    (fun e => if (S.filter fun u => e u ≤ e w).card ≤ k then (1:ℚ) else 0))
  refine sum_congr rfl fun e _ => ?_
  have eq : (S.filter fun u => e u ≤ e v).card =
      (S.filter fun u => E e u ≤ E e w).card := by
    apply card_equiv s
    intro x
    have ev : E e w = e v := by simp [E,s]
    have ex : E e (s x) = e x := by simp [E]
    rw [mem_filter,mem_filter,ex,ev,← mem]
  rw [eq]

lemma average {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (v : V) (hv : v ∈ S) (k : ℕ) :
    (∑ e : V ≃ Fin (Fintype.card V),
      if (S.filter fun u => e u ≤ e v).card ≤ k then (1:ℚ) else 0) =
      (Fintype.card (V ≃ Fin (Fintype.card V)) : ℚ) *
        (((min k S.card:ℕ):ℚ) / S.card) := by
  let c := fun w => ∑ e : V ≃ Fin (Fintype.card V),
    if (S.filter fun u => e u ≤ e w).card ≤ k then (1:ℚ) else 0
  have h : (∑ w ∈ S, c w) = (S.card:ℚ) * c v := by
    rw [sum_congr rfl (fun w hw => show c w = c v from same_frequency S w v hw hv k)]
    rw [sum_const,nsmul_eq_mul]
  have hs : (0:ℚ) < S.card := by exact_mod_cast card_pos.mpr ⟨v,hv⟩
  rw [← mul_div_assoc,eq_div_iff hs.ne',mul_comm _ (S.card:ℚ),← h]
  unfold c
  rw [sum_comm]
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,initial_count,card_univ]

end ForestOrder

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun _ _ _ S v hv k => ForestOrder.average S v hv k

