import OMAReductions.R_Constant14_c14_lower_bound_improved_R1_H2_R2
import Mathlib

/-!
# Simultaneous finite support for machine sentences

Only the multiset of axioms is needed from a formal proof. Derivations
are reused with the original multiplicities and a new membership proof.
-/
-- Credit: @ihor-sokoliuk

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing Turing.BusyBeaver
open scoped Classical

private theorem weaken {T U : SetTheory} {σ : SetTheorySentence} (h : T ⊆ U)
    (p : Entailment.Provable T σ) : Entailment.Provable U σ := by
  change Nonempty (Theory.Proof T σ) at p
  obtain ⟨⟨Γ, hΓ, deriv⟩⟩ := p
  change Nonempty (Theory.Proof U σ)
  exact ⟨⟨Γ, fun _ ha => h (hΓ _ ha), deriv⟩⟩

private theorem one_support (U : SetTheory) (σ : SetTheorySentence) :
    ∃ F : Finset SetTheorySentence, (↑F : SetTheory) ⊆ U ∧
      (Entailment.Provable U σ → Entailment.Provable (↑F : SetTheory) σ) := by
  by_cases h : Entailment.Provable U σ
  · change Nonempty (Theory.Proof U σ) at h
    obtain ⟨⟨Γ, hΓ, deriv⟩⟩ := h
    refine ⟨Γ.toFinset, ?_, ?_⟩
    · intro ψ hψ
      exact hΓ ψ (Multiset.mem_toFinset.mp hψ)
    · intro _
      change Nonempty (Theory.Proof (↑Γ.toFinset : SetTheory) σ)
      exact ⟨⟨Γ, fun _ hψ => Multiset.mem_toFinset.mpr hψ, deriv⟩⟩
  · exact ⟨∅, by simp, fun p => (h p).elim⟩

private theorem family_support {ι : Type} [Finite ι] (U : SetTheory)
    (σ : ι → SetTheorySentence) :
    ∃ F : Finset SetTheorySentence, (↑F : SetTheory) ⊆ U ∧
      ∀ T : SetTheory, (↑F : SetTheory) ⊆ T → T ⊆ U →
        ∀ i, Entailment.Provable T (σ i) ↔ Entailment.Provable U (σ i) := by
  let _ := Fintype.ofFinite ι
  choose A sub proof using fun i => one_support U (σ i)
  refine ⟨Finset.univ.biUnion A, ?_, ?_⟩
  · intro ψ hψ
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hψ
    exact sub i hi
  · intro T lo hi i
    have inc : (↑(A i) : SetTheory) ⊆ T :=
      fun _ h => lo (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)
    exact ⟨weaken hi, fun p => weaken inc (proof i p)⟩

private theorem finite_tables (n : ℕ) [NeZero n] :
    Finite (Machine (Fin 2) (Fin n)) := by
  let _ : Finite Dir := Finite.of_surjective
    (fun b : Bool => if b then Dir.left else Dir.right) (by
      intro d
      cases d
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩)
  let _ : Finite (Stmt (Fin 2)) := Finite.of_surjective
    (fun p : Fin 2 × Dir => Stmt.write p.1 p.2) (by
      rintro ⟨s, d⟩
      exact ⟨(s, d), rfl⟩)
  unfold Machine
  infer_instance

theorem OMA.solution : OMA.R_Constant14_c14_lower_bound_improved_R1_H2_R2.H2 := by
  intro U K
  induction K with
  | zero =>
    refine ⟨∅, by simp, ?_⟩
    intro T lo hi n inst le M
    exact (inst.out (by omega)).elim
  | succ K ih =>
    obtain ⟨F, hF, stable⟩ := ih
    let _ := finite_tables (K + 1)
    let signed (i : Machine (Fin 2) (Fin (K + 1)) × Bool) :=
      if i.2 then Constant14.halts i.1 else ∼Constant14.halts i.1
    obtain ⟨G, hG, signs⟩ := family_support U signed
    refine ⟨F ∪ G, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hF hG
    · intro T lo hi n inst le M
      rw [Finset.coe_union, Set.union_subset_iff] at lo
      rcases Nat.eq_or_lt_of_le le with h | h
      · subst n
        exact ⟨signs T lo.2 hi (M, true), signs T lo.2 hi (M, false)⟩
      · exact stable T lo.1 hi n (by omega) M

