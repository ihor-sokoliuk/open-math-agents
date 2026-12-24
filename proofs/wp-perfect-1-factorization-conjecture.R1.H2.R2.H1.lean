import OMAReductions.R_wp_perfect_1_factorization_conjecture_R1_H2_R2

-- Credit: @ihor-sokoliuk

/-!
Toggle one redundant event. Every initial union of marks is unchanged,
so the same redundant events are available after the toggle, and the
same choice reverses it. This works for arbitrary ties in rank.
-/

theorem OMA.solution : OMA.R_wp_perfect_1_factorization_conjecture_R1_H2_R2.H1 := by
  classical
  intro α β _ _ E M r W hw
  rcases E.eq_empty_or_nonempty with h | he
  · simp [h]
  let earlier (T : Finset α) (e : α) := (T.filter (fun f => r f < r e)).biUnion M
  let ok (T : Finset α) := ∀ e ∈ E, ¬ M e ⊆ earlier T e
  let bad (T : Finset α) := E.filter (fun e => M e ⊆ earlier T e)
  let pick (D : Finset α) := if h : D.Nonempty then h.choose else he.choose
  let pivot (T : Finset α) := pick (bad T)
  let flip (T : Finset α) (e : α) := if e ∈ T then T.erase e else insert e T
  let g (T : Finset α) := flip T (pivot T)
  let B := E.powerset.filter (fun T => ¬ ok T)
  have hp (T : Finset α) (hT : T ∈ B) : pivot T ∈ E ∧ M (pivot T) ⊆ earlier T (pivot T) := by
    have hn : (bad T).Nonempty := by
      by_contra h
      apply (Finset.mem_filter.mp hT).2
      exact fun e hx hsub => h ⟨e, Finset.mem_filter.mpr ⟨hx,hsub⟩⟩
    have hm : pivot T ∈ bad T := by
      simp only [pivot, pick, dif_pos hn]
      exact hn.choose_spec
    exact Finset.mem_filter.mp hm
  have insert_eq (T : Finset α) (e : α) (h : M e ⊆ earlier T e)
      (P : α → Prop) [DecidablePred P] (down : P e → ∀ f, r f < r e → P f) :
      ((insert e T).filter P).biUnion M = (T.filter P).biUnion M := by
    rw [Finset.filter_insert]
    split
    · rename_i hP
      rw [Finset.biUnion_insert]
      apply Finset.union_eq_right.mpr
      apply h.trans
      apply Finset.biUnion_subset_biUnion_of_subset_left
      intro f hf
      obtain ⟨hfT,hf'⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨hfT,down hP f hf'⟩
    · rfl
  have fixed (T : Finset α) (hT : T ∈ B) (P : α → Prop) [DecidablePred P]
      (down : P (pivot T) → ∀ f, r f < r (pivot T) → P f) :
      ((g T).filter P).biUnion M = (T.filter P).biUnion M := by
    have hs := (hp T hT).2
    dsimp only [g,flip]
    split
    · rename_i ht
      have same : earlier (T.erase (pivot T)) (pivot T) = earlier T (pivot T) := by
        unfold earlier
        rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]
      have h := insert_eq (T.erase (pivot T)) (pivot T) (same.symm ▸ hs) P down
      rw [Finset.insert_erase ht] at h
      exact h.symm
    · exact insert_eq _ _ hs P down
  have kept (T : Finset α) (hT : T ∈ B) : ∀ e, earlier (g T) e = earlier T e :=
    fun e => fixed T hT (fun f => r f < r e) (fun h _ h' => lt_trans h' h)
  have mem (T : Finset α) (hT : T ∈ B) : g T ∈ B := by
    obtain ⟨hsub,_⟩ := Finset.mem_filter.mp hT
    have h := Finset.mem_powerset.mp hsub
    obtain ⟨he,hm⟩ := hp T hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_⟩
    · dsimp only [g,flip]
      split
      · exact (Finset.erase_subset _ _).trans h
      · exact Finset.insert_subset he h
    · intro ok'
      exact ok' _ he (by rw [kept T hT]; exact hm)
  have undo (T : Finset α) (hT : T ∈ B) : g (g T) = T := by
    have same : pivot (g T) = pivot T := by
      have heq : bad (g T) = bad T := by simp only [bad,kept T hT]
      exact congrArg pick heq
    change flip (g T) (pivot (g T)) = T
    rw [same]
    by_cases ht : pivot T ∈ T
    · simp [g,flip,ht]
    · simp [g,flip,ht,Finset.erase_insert ht]
  let term (T : Finset α) := (-1 : ℤ)^T.card * W T
  have zero : (∑ T ∈ B, term T) = 0 := by
    refine Finset.sum_involution (fun T _ => g T) ?_ ?_ mem undo
    · intro T hT
      have eq : W (g T) = W T := by
        apply hw
        simpa using fixed T hT (fun _ => True) (fun _ _ _ => trivial)
      dsimp only [term]
      rw [eq]
      by_cases ht : pivot T ∈ T
      · have hc : (g T).card + 1 = T.card := by
          simp only [g,flip,if_pos ht,Finset.card_erase_add_one ht]
        rw [← hc,pow_succ]
        ring
      · have hc : (g T).card = T.card + 1 := by
          simp only [g,flip,if_neg ht,Finset.card_insert_of_notMem ht]
        rw [hc,pow_succ]
        ring
    · intro T _ _ eq
      by_cases ht : pivot T ∈ T
      · have h : pivot T ∉ g T := by simp [g,flip,ht]
        exact h (eq.symm ▸ ht)
      · have h : pivot T ∈ g T := by simp [g,flip,ht]
        rw [eq] at h
        exact ht h
  have h := Finset.sum_filter_add_sum_filter_not E.powerset ok term
  rw [show (∑ T ∈ E.powerset.filter (fun T => ¬ ok T), term T) = 0 from zero, add_zero] at h
  exact h.symm
