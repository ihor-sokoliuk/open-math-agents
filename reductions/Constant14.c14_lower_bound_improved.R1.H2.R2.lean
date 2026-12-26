import OMAReductions.R_Constant14_c14_lower_bound_improved_R1
import Mathlib

/-!
# Cofinal finite fragments for the exclusion of state count six

Each formula has finite proof support. Uniformly over all machines up
to any fixed bound, one finite fragment stabilizes both signs. Thus we
can test a cofinal family of finite fragments, letting both the branch
and the earlier witness depend on the fragment. No lower bound, soundness
or consistency assumption is needed.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_Constant14_c14_lower_bound_improved_R1_H2_R2

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing Turing.BusyBeaver
open scoped Classical

/-- The alternative holds on a cofinal collection of finite fragments. -/
def H1 : Prop :=
  ∀ F : Finset SetTheorySentence, (↑F : SetTheory) ⊆ 𝗭𝗙𝗖 →
    ∃ G : Finset SetTheorySentence, F ⊆ G ∧ (↑G : SetTheory) ⊆ 𝗭𝗙𝗖 ∧
    let T : SetTheory := ↑G
    (∀ M : Machine (Fin 2) (Fin 6),
      Entailment.Provable T (Constant14.halts M) ∨
      Entailment.Provable T (∼Constant14.halts M)) ∨
    (∃ (n : ℕ) (_ : NeZero n) (M : Machine (Fin 2) (Fin n)), n < 6 ∧
      ¬ Entailment.Provable T (Constant14.halts M) ∧
      ¬ Entailment.Provable T (∼Constant14.halts M))

/-- Simultaneous stabilization for both proof signs up to any state bound. -/
def H2 : Prop :=
  ∀ (U : SetTheory) (K : ℕ), ∃ F : Finset SetTheorySentence, (↑F : SetTheory) ⊆ U ∧
    ∀ T : SetTheory, (↑F : SetTheory) ⊆ T → T ⊆ U →
    ∀ (n : ℕ) [NeZero n], n ≤ K → ∀ M : Machine (Fin 2) (Fin n),
      (Entailment.Provable T (Constant14.halts M) ↔
        Entailment.Provable U (Constant14.halts M)) ∧
      (Entailment.Provable T (∼Constant14.halts M) ↔
        Entailment.Provable U (∼Constant14.halts M))

theorem inf_test (S : Set ℕ) :
    6 ≠ sInf S ↔ 6 ∉ S ∨ ∃ n ∈ S, n < 6 := by
  constructor
  · intro h
    by_cases h6 : 6 ∈ S
    · exact .inr ⟨sInf S, Nat.sInf_mem ⟨6, h6⟩, lt_of_le_of_ne (Nat.sInf_le h6) h.symm⟩
    exact .inl h6
  · rintro (h | ⟨n, hn, lt⟩) eq
    · have pos : 0 < sInf S := by omega
      exact h (eq.symm ▸ Nat.sInf_mem (Nat.nonempty_of_pos_sInf pos))
    · have := Nat.sInf_le hn
      omega

theorem alternative (T : SetTheory)
    (stable :
    ∀ (n : ℕ) [NeZero n], n ≤ 6 → ∀ M : Machine (Fin 2) (Fin n),
      (Entailment.Provable T (Constant14.halts M) ↔
        Entailment.Provable 𝗭𝗙𝗖 (Constant14.halts M)) ∧
      (Entailment.Provable T (∼Constant14.halts M) ↔
        Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M))) :
    6 ≠ Constant14.C14 ↔
    (∀ M : Machine (Fin 2) (Fin 6),
      Entailment.Provable T (Constant14.halts M) ∨
      Entailment.Provable T (∼Constant14.halts M)) ∨
    (∃ (n : ℕ) (_ : NeZero n) (M : Machine (Fin 2) (Fin n)), n < 6 ∧
      ¬ Entailment.Provable T (Constant14.halts M) ∧
      ¬ Entailment.Provable T (∼Constant14.halts M)) := by
  unfold Constant14.C14
  rw [inf_test]
  apply or_congr
  · constructor
    · intro h M
      by_contra none
      obtain ⟨pos, neg⟩ := not_or.mp none
      obtain ⟨s, t⟩ := stable 6 le_rfl M
      exact h ⟨inferInstance, M, mt s.mpr pos, mt t.mpr neg⟩
    · rintro decide ⟨inst, M, pos, neg⟩
      obtain ⟨s, t⟩ := stable 6 le_rfl M
      exact (decide M).elim (fun h => pos (s.mp h)) (fun h => neg (t.mp h))
  · constructor
    · rintro ⟨n, ⟨inst, M, pos, neg⟩, lt⟩
      obtain ⟨s, t⟩ := stable n lt.le M
      exact ⟨n, inst, M, lt, mt s.mp pos, mt t.mp neg⟩
    · rintro ⟨n, inst, M, lt, pos, neg⟩
      obtain ⟨s, t⟩ := stable n lt.le M
      exact ⟨n, ⟨inst, M, mt s.mpr pos, mt t.mpr neg⟩, lt⟩

/-- The same fixed branch works throughout the interval of theories
above the stabilizing fragment. In the second branch even the witness
can be fixed. -/
theorem eventual (support : H2) (h : 6 ≠ Constant14.C14) :
    ∃ F : Finset SetTheorySentence, (↑F : SetTheory) ⊆ 𝗭𝗙𝗖 ∧
    ((∀ T : SetTheory, (↑F : SetTheory) ⊆ T → T ⊆ 𝗭𝗙𝗖 →
      ∀ M : Machine (Fin 2) (Fin 6),
        Entailment.Provable T (Constant14.halts M) ∨
        Entailment.Provable T (∼Constant14.halts M)) ∨
    (∃ (n : ℕ) (_ : NeZero n) (M : Machine (Fin 2) (Fin n)), n < 6 ∧
      ∀ T : SetTheory, (↑F : SetTheory) ⊆ T → T ⊆ 𝗭𝗙𝗖 →
        ¬ Entailment.Provable T (Constant14.halts M) ∧
        ¬ Entailment.Provable T (∼Constant14.halts M))) := by
  obtain ⟨F, hF, stable⟩ := support 𝗭𝗙𝗖 6
  refine ⟨F, hF, ?_⟩
  rcases (alternative 𝗭𝗙𝗖 (stable 𝗭𝗙𝗖 hF (Set.Subset.refl _))).mp h with
    decide | ⟨n, inst, M, lt, pos, neg⟩
  · left
    intro T lo hi M
    obtain ⟨s, t⟩ := stable T lo hi 6 le_rfl M
    exact (decide M).imp s.mpr t.mpr
  · right
    refine ⟨n, inst, M, lt, ?_⟩
    intro T lo hi
    obtain ⟨s, t⟩ := stable T lo hi n lt.le M
    exact ⟨mt s.mp pos, mt t.mp neg⟩

theorem necessary (support : H2) (h : 6 ≠ Constant14.C14) : H1 := by
  intro F hF
  obtain ⟨G, hG, fixed⟩ := eventual support h
  have lo : (↑G : SetTheory) ⊆ ↑(F ∪ G) := by simp
  have hi : (↑(F ∪ G) : SetTheory) ⊆ 𝗭𝗙𝗖 := by
    rw [Finset.coe_union]
    exact Set.union_subset hF hG
  refine ⟨F ∪ G, Finset.subset_union_left, hi, ?_⟩
  rcases fixed with decide | ⟨n, inst, M, lt, indep⟩
  · exact .inl (decide _ lo hi)
  · exact .inr ⟨n, inst, M, lt, indep _ lo hi⟩

theorem main : H1 → H2 → OMA.R_Constant14_c14_lower_bound_improved_R1.H2 := by
  intro cofinal support
  obtain ⟨F, hF, stable⟩ := support 𝗭𝗙𝗖 6
  obtain ⟨G, lo, hi, hit⟩ := cofinal F hF
  exact (alternative ↑G (stable ↑G (Finset.coe_subset.mpr lo) hi)).mpr hit

end OMA.R_Constant14_c14_lower_bound_improved_R1_H2_R2

