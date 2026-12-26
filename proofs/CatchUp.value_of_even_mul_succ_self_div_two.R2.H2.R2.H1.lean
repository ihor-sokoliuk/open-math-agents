import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R2_H2_R2

-- Credit: @ihor-sokoliuk

/-! # Whole-turn minimax in Catch-Up

We extend the largest-last idea from our PR #357874 to arbitrary gaps
including zero, both minimax thresholds, and sets that may contain 0.
Only the merged reductions are imported. We use @bodomain's one-move
unfolding and Outcome.best lemmas from R2. -/

open CatchUp Finset OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2

namespace OMA.WholeTurn

def ok (strict : Bool) (o : Outcome) : Prop :=
  if strict then o = .win else o ≠ .loss

lemma all_loss (l : List Outcome) (h : ∀ o ∈ l, o = .loss) : Outcome.best l = .loss := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    have h0 := h o (by simp)
    subst o
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

lemma best (b : Bool) (l : List Outcome) :
    ok b (Outcome.best l) ↔ ∃ o ∈ l, ok b o := by
  cases b
  · change Outcome.best l ≠ .loss ↔ ∃ o ∈ l, o ≠ .loss
    constructor
    · intro h
      by_contra! hn
      exact h (all_loss _ hn)
    · rintro ⟨o,ho,h⟩
      exact best_ne_loss ho h
  · change Outcome.best l = .win ↔ ∃ o ∈ l, o = .win
    constructor
    · intro h
      by_contra! hn
      exact best_ne_win hn h
    · rintro ⟨o,ho,h⟩
      exact best_eq_win_of_mem ho h

noncomputable def pick (S : Finset ℕ) (s t x : ℕ) : Outcome :=
  if s+x ≥ t then (valueAux (S.erase x) t (s+x) false).neg
  else valueAux (S.erase x) (s+x) t false

lemma move (b : Bool) (S : Finset ℕ) (s t : ℕ) (hn : S ≠ ∅) (ht : t ≤ s + S.sum id) :
    ok b (valueAux S s t false) ↔ ∃ x ∈ S, ok b (pick S s t x) := by
  rw [valueAux_unfold S s t hn ht, best]
  constructor
  · rintro ⟨o,ho,h⟩
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ho
    exact ⟨x.1,x.2,h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨_, List.mem_map.mpr ⟨⟨x,hx⟩, by simp, rfl⟩, h⟩

lemma remove (S T : Finset ℕ) (x : ℕ) : S.erase x \ T = S \ insert x T := by
  ext y
  simp only [mem_sdiff,mem_erase,mem_insert]
  tauto

def offer (b : Bool) (S : Finset ℕ) (s t : ℕ) : Prop :=
  ∃ T ⊆ S, ∃ x ∈ S \ T, (T = ∅ ∨ s+T.sum id < t) ∧ t ≤ s+T.sum id+x ∧
    ok b (valueAux ((S \ T).erase x) t (s+T.sum id+x) false).neg

lemma forward (b : Bool) (S : Finset ℕ) (s t : ℕ) (le : s ≤ t)
    (h : ok b (valueAux S s t false)) :
    (S = ∅ ∧ s = t ∧ b = false) ∨ offer b S s t := by
  induction S using Finset.strongInductionOn generalizing s with
  | _ S ih =>
    by_cases hn : S = ∅
    · subst S
      left
      rw [valueAux] at h
      rcases le.eq_or_lt with eq | lt
      · subst t
        cases b <;> simp [ok] at h ⊢
      · cases b <;> simp [ok,lt,not_lt.mpr le] at h
    have ht : t ≤ s + S.sum id := by
      by_contra! hl
      have hlose : valueAux S s t false = .loss := by
        rw [valueAux, if_neg hn, if_pos (show s + (∑ x ∈ S, x) < t from hl)]
      rw [hlose] at h
      cases b <;> simp [ok] at h
    right
    obtain ⟨x,hx,hp⟩ := (move b S s t hn ht).mp h
    unfold pick at hp
    split at hp
    · rename_i he
      exact ⟨∅,empty_subset _,x,by simpa using hx,Or.inl rfl,by simpa using he,by simpa using hp⟩
    · rename_i he
      have lt : s+x < t := by omega
      rcases ih (S.erase x) (erase_ssubset hx) (s+x) lt.le hp with ⟨_,e,_⟩ | ⟨T,hT,y,hy,hprev,hc,hv⟩
      · omega
      have hxt : x ∉ T := fun h => (mem_erase.mp (hT h)).1 rfl
      have heq : s+(insert x T).sum id = s+x+T.sum id := by
        rw [sum_insert hxt, id_eq, add_assoc]
      have sub : insert x T ⊆ S := insert_subset hx (hT.trans (erase_subset _ _))
      rw [remove] at hy hv
      have small : s+(insert x T).sum id < t := by
        rw [heq]
        by_cases h0 : T = ∅
        · simpa [h0] using lt
        · exact hprev.resolve_left h0
      refine ⟨insert x T,sub,y,hy,Or.inr small,?_,?_⟩
      · rwa [heq]
      · rwa [heq]

lemma backward (b : Bool) (S : Finset ℕ) (s t : ℕ) (h : offer b S s t) :
    ok b (valueAux S s t false) := by
  obtain ⟨T,hT,x,hx,small,big,hv⟩ := h
  induction T using Finset.induction_on generalizing S s with
  | empty =>
    have hm := (mem_sdiff.mp hx).1
    have le : t ≤ s+x := by simpa using big
    have lim : x ≤ S.sum id := by
      have : (S.erase x).sum id + x = S.sum id := sum_erase_add S id hm
      omega
    refine (move b S s t (nonempty_iff_ne_empty.mp ⟨x,hm⟩) (by omega)).mpr ⟨x,hm,?_⟩
    rw [pick, if_pos le]
    simpa using hv
  | @insert y T hy ih =>
    have hm : y ∈ S := hT (mem_insert_self _ _)
    have bound : t ≤ s+S.sum id := by
      have sub := insert_subset (mem_sdiff.mp hx).1 hT
      have sum : (insert x (insert y T)).sum id ≤ S.sum id :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      rw [sum_insert (mem_sdiff.mp hx).2] at sum
      change x + (insert y T).sum id ≤ S.sum id at sum
      omega
    have heq : s+(insert y T).sum id = s+y+T.sum id := by
      rw [sum_insert hy, id_eq, add_assoc]
    have lt := small.resolve_left (insert_nonempty _ _).ne_empty
    rw [heq] at lt big hv
    refine (move b S s t (nonempty_iff_ne_empty.mp ⟨y,hm⟩) bound).mpr ⟨y,hm,?_⟩
    rw [pick, if_neg (show ¬ s+y ≥ t by omega)]
    have sub : T ⊆ S.erase y := by
      intro z hz
      exact mem_erase.mpr ⟨fun e => hy (e ▸ hz), hT (mem_insert_of_mem hz)⟩
    rw [← remove] at hx hv
    exact ih (S.erase y) (s+y) sub hx (Or.inr lt) big hv

def legal (S : Finset ℕ) (d : ℕ) (U : Finset ℕ) : Prop :=
  U ⊆ S ∧ U.Nonempty ∧ d ≤ U.sum id ∧ (U.card = 1 ∨ U.sum id < d + U.sup id)

lemma combine (S T : Finset ℕ) (x : ℕ) : (S \ T).erase x = S \ insert x T := by
  ext a
  simp only [mem_erase,mem_sdiff,mem_insert]
  tauto

lemma largest (b : Bool) (S : Finset ℕ) (s d : ℕ) :
    offer b S s (s+d) ↔
      ∃ U, legal S d U ∧ ok b (valueAux (S \ U) (s+d) (s+U.sum id) false).neg := by
  constructor
  · rintro ⟨T,hT,x,hx,small,big,hv⟩
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
    have he : (insert x T).sum id = x + T.sum id := by rw [sum_insert hn, id_eq]
    have ma : x ≤ (insert x T).sup id := le_sup (f := id) (mem_insert_self _ _)
    refine ⟨insert x T,⟨insert_subset hm hT,insert_nonempty _ _,by omega,?_⟩,?_⟩
    · rcases small with rfl | h
      · left; simp
      · right; omega
    · rw [combine, show s+T.sum id+x = s+(insert x T).sum id by omega] at hv
      exact hv
  · rintro ⟨U,⟨sub,ne,big,small⟩,h⟩
    obtain ⟨x,hx,hmax⟩ := exists_mem_eq_sup U ne id
    have he : (U.erase x).sum id + x = U.sum id := sum_erase_add U id hx
    change U.sup id = x at hmax
    refine ⟨U.erase x,(erase_subset x U).trans sub,x,
      mem_sdiff.mpr ⟨sub hx,notMem_erase x U⟩,?_,by omega,?_⟩
    · rcases small with one | lt
      · left
        rw [← card_eq_zero, card_erase_of_mem hx, one]
      · right; omega
    · rw [combine, insert_erase hx, show s+(U.erase x).sum id+x = s+U.sum id by omega]
      exact h

lemma threshold (b : Bool) (S : Finset ℕ) (s d : ℕ) :
    ok b (valueAux S s (s+d) false) ↔
      (S = ∅ ∧ d = 0 ∧ b = false) ∨
      ∃ U, legal S d U ∧ ok b (valueAux (S \ U) (s+d) (s+U.sum id) false).neg := by
  rw [← largest]
  constructor
  · intro h
    rcases forward b S s (s+d) (by omega) h with ⟨he,hd,hb⟩ | h
    · exact Or.inl ⟨he, by omega,hb⟩
    · exact Or.inr h
  · rintro (⟨rfl,rfl,rfl⟩ | h)
    · rw [valueAux]; simp [ok]
    · exact backward _ _ _ _ h

lemma neg_win (o : Outcome) : o.neg = .win ↔ o = .loss := by cases o <;> decide
lemma neg_loss (o : Outcome) : o.neg = .loss ↔ o = .win := by cases o <;> decide

end OMA.WholeTurn

open OMA.WholeTurn

theorem OMA.solution : OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2_H2_R2.H1 := by
  intro S s d
  constructor
  · simpa [ok,legal,neg_win] using threshold true S s d
  · simpa [ok,legal,neg_loss] using threshold false S s d
