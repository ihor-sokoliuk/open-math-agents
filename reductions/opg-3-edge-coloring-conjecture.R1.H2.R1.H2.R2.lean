import OMAReductions.R_opg_3_edge_coloring_conjecture_R1_H2_R1

/-!
# Deletion by sign-preserving unit rerouting

Relative to any orientation admitting a positive integral flow in [1,3],
an edge can be deleted while preserving the other signs exactly when
every cut across which it leaves has at most three incoming edges per
other outgoing edge. The remaining problem concerns graphs for which
every edge of every such orientation has an obstructing cut.

Uses the multigraph encoding and incidence formula of @lzvxck in the
parent reduction.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1_H2_R2

open Finset
open OMA.S_opg_3_edge_coloring_conjecture
open OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1

/-- Remaining case. The cut condition depends only on the orientation
once a positive flow certifies that this orientation is feasible. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (underlying src tgt).Connected → 2 < Fintype.card V →
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
    ¬ (∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ src e₁ ≠ tgt e₁ ∧
      ((src e₂ = src e₁ ∧ tgt e₂ = tgt e₁) ∨ (src e₂ = tgt e₁ ∧ tgt e₂ = src e₁))) →
    (underlying src tgt).CliqueFree 3 →
    ¬ (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ (underlying src tgt).Adj a b ∧
      (underlying src tgt).Adj b c ∧ (underlying src tgt).Adj c d ∧ (underlying src tgt).Adj d a) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) →
    (∀ a b : E → V, (∀ d, (a d = src d ∧ b d = tgt d) ∨ (a d = tgt d ∧ b d = src d)) →
      (∃ f : E → ℤ, (∀ d, 1 ≤ f d ∧ f d ≤ 3) ∧ IsConservative a b f) →
      ∀ e : E, ∃ S : Finset V, a e ∈ S ∧ b e ∉ S ∧
        3 * (univ.filter (fun d => a d ∈ S ∧ b d ∉ S)).card <
          (univ.filter (fun d => a d ∉ S ∧ b d ∈ S)).card + 3) →
      ∃ e : E, ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
        IsConservative src tgt f

/-- A single augmentation or an explicit saturated cut, valid on every
finite directed multigraph including loops and parallel edges. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (a b : E → V)
    (e : E) (f : E → ℤ), (∀ d, 1 ≤ f d ∧ f d ≤ 3) → IsConservative a b f →
    (∃ g : E → ℤ, g e = f e - 1 ∧ (∀ d, d ≠ e → 1 ≤ g d ∧ g d ≤ 3) ∧
      IsConservative a b g) ∨
    ∃ S : Finset V, a e ∈ S ∧ b e ∉ S ∧
      (∀ d, d ≠ e → a d ∈ S → b d ∉ S → f d = 3) ∧
      (∀ d, a d ∉ S → b d ∈ S → f d = 1)

/-- Summing the incidence equations over S cancels all interior edges. -/
theorem cut_balance {V E : Type} [DecidableEq V] [Fintype E] (a b : E → V)
    (f : E → ℤ) (hc : IsConservative a b f) (S : Finset V) :
    ∑ d ∈ univ.filter (fun d => a d ∉ S ∧ b d ∈ S), f d =
      ∑ d ∈ univ.filter (fun d => a d ∈ S ∧ b d ∉ S), f d := by
  have hh := (isConservative_iff V E a b f).mp hc
  have hs : (∑ v ∈ S, ∑ d : E,
      ((if b d = v then (1 : ℤ) else 0) - (if a d = v then (1 : ℤ) else 0)) * f d) = 0 :=
    sum_eq_zero fun v _ => hh v
  rw [sum_comm] at hs
  simp only [← sum_mul, sum_sub_distrib, sum_ite_eq] at hs
  rw [sum_filter, sum_filter, ← sub_eq_zero, ← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl ?_) hs
  intro d _
  by_cases ha : a d ∈ S <;> by_cases hb : b d ∈ S <;> simp [ha, hb]

/-- A saturated cut measures the exact number of units that must remain
on e. In particular a blocked unit has one more incoming edge than
three times the number of other outgoing edges. -/
theorem saturated_count {V E : Type} [DecidableEq V] [Fintype E] (a b : E → V)
    (e : E) (f : E → ℤ) (hc : IsConservative a b f) (S : Finset V)
    (ha : a e ∈ S) (hb : b e ∉ S)
    (hout : ∀ d, d ≠ e → a d ∈ S → b d ∉ S → f d = 3)
    (hin : ∀ d, a d ∉ S → b d ∈ S → f d = 1) :
    ((univ.filter (fun d => a d ∉ S ∧ b d ∈ S)).card : ℤ) + 3 =
      3 * ((univ.filter (fun d => a d ∈ S ∧ b d ∉ S)).card : ℤ) + f e := by
  classical
  let A := univ.filter (fun d => a d ∈ S ∧ b d ∉ S)
  let B := univ.filter (fun d => a d ∉ S ∧ b d ∈ S)
  have he : e ∈ A := mem_filter.mpr ⟨mem_univ _, ha, hb⟩
  have hi : (∑ d ∈ B, f d) = ∑ _d ∈ B, (1:ℤ) := by
    refine sum_congr rfl (fun d hd => ?_)
    exact hin d (mem_filter.mp hd).2.1 (mem_filter.mp hd).2.2
  have ho : (∑ d ∈ A.erase e, f d) = ∑ _d ∈ A.erase e, (3:ℤ) := by
    refine sum_congr rfl (fun d hd => ?_)
    obtain ⟨hne, hd'⟩ := mem_erase.mp hd
    exact hout d hne (mem_filter.mp hd').2.1 (mem_filter.mp hd').2.2
  have bal : (∑ d ∈ B, f d) = ∑ d ∈ A, f d := cut_balance a b f hc S
  rw [hi, ← add_sum_erase A f he, ho, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at bal
  have hcard := card_erase_add_one he
  change (B.card : ℤ) + 3 = 3 * A.card + f e
  omega

/-- Exact cut criterion for deleting e while preserving the other signs.
The cut inequality is independent of the particular starting flow. -/
theorem deletion_iff (h2 : H2) {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (a b : E → V) (e : E) (f : E → ℤ) (hf : ∀ d, 1 ≤ f d ∧ f d ≤ 3)
    (hc : IsConservative a b f) :
    (∃ g : E → ℤ, g e = 0 ∧ (∀ d, d ≠ e → 1 ≤ g d ∧ g d ≤ 3) ∧
      IsConservative a b g) ↔
    ∀ S : Finset V, a e ∈ S → b e ∉ S →
      (univ.filter (fun d => a d ∉ S ∧ b d ∈ S)).card + 3 ≤
        3 * (univ.filter (fun d => a d ∈ S ∧ b d ∉ S)).card := by
  classical
  constructor
  · rintro ⟨g, he0, hg, hcg⟩ S ha hb
    let A := univ.filter (fun d => a d ∈ S ∧ b d ∉ S)
    let B := univ.filter (fun d => a d ∉ S ∧ b d ∈ S)
    have he : e ∈ A := mem_filter.mpr ⟨mem_univ _, ha, hb⟩
    have hi : (∑ _d ∈ B, (1:ℤ)) ≤ ∑ d ∈ B, g d := by
      refine sum_le_sum fun d hd => (hg d ?_).1
      rintro rfl
      exact (mem_filter.mp hd).2.1 ha
    have ho : (∑ d ∈ A.erase e, g d) ≤ ∑ _d ∈ A.erase e, (3:ℤ) :=
      sum_le_sum fun d hd => (hg d (mem_erase.mp hd).1).2
    have bal : (∑ d ∈ B, g d) = ∑ d ∈ A, g d := cut_balance a b g hcg S
    rw [← add_sum_erase A g he, he0, zero_add] at bal
    have hs := hi.trans (bal.le.trans ho)
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hs
    have hcard := card_erase_add_one he
    change B.card + 3 ≤ 3 * A.card
    omega
  · intro hcuts
    suffices ∀ m : ℕ, ∀ p : E → ℤ, (∀ d, 1 ≤ p d ∧ p d ≤ 3) →
        IsConservative a b p → p e ≤ (m : ℤ) →
        ∃ g : E → ℤ, g e = 0 ∧ (∀ d, d ≠ e → 1 ≤ g d ∧ g d ≤ 3) ∧
          IsConservative a b g from this 3 f hf hc (hf e).2
    intro m
    induction m with
    | zero =>
      intro p hp _ hm
      have := hp e
      omega
    | succ m ih =>
      intro p hp hcp hm
      have he := hp e
      rcases h2 V E a b e p hp hcp with ⟨g, hz, hg, hcg⟩ | ⟨S, ha, hb, hout, hin⟩
      · by_cases he0 : g e = 0
        · exact ⟨g, he0, hg, hcg⟩
        apply ih g _ hcg (by omega)
        intro d
        by_cases hd : d = e
        · subst d
          omega
        exact hg d hd
      · have hs := saturated_count a b e p hcp S ha hb hout hin
        have hh := hcuts S ha hb
        omega

/-- Translate back to the original reference directions, including loops. -/
theorem reorient {V E : Type} [DecidableEq V] [Fintype E] (src tgt a b : E → V)
    (hor : ∀ d, (a d = src d ∧ b d = tgt d) ∨ (a d = tgt d ∧ b d = src d))
    (e : E) (g : E → ℤ) (hz : g e = 0) (hg : ∀ d, d ≠ e → 1 ≤ g d ∧ g d ≤ 3)
    (hc : IsConservative a b g) :
    ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
      IsConservative src tgt f := by
  let f (d : E) := if a d = src d ∧ b d = tgt d then g d else -g d
  refine ⟨f, by simp [f, hz], ?_, (isConservative_iff V E src tgt f).mpr ?_⟩
  · intro d hd
    have hh := hg d hd
    simp only [f]
    split <;> simp only [abs_neg, abs_of_nonneg (show 0 ≤ g d by omega)] <;> omega
  · intro v
    refine Eq.trans (sum_congr rfl ?_) ((isConservative_iff V E a b g).mp hc v)
    intro d _
    unfold f
    by_cases h : a d = src d ∧ b d = tgt d
    · rw [if_pos h, h.1, h.2]
    · obtain ⟨ha, hb⟩ := (hor d).resolve_left h
      rw [if_neg h, ha, hb]
      ring

theorem main : H1 → H2 → OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 V E _ _ _ src tgt hconn hcard hdeg hnopar hcf hsq hflow
  by_contra hbad
  apply hbad
  apply h1 V E src tgt hconn hcard hdeg hnopar hcf hsq hflow
  rintro a b hor ⟨f, hf, hc⟩ e
  by_contra! hcuts
  obtain ⟨g, hz, hg, hcg⟩ := (deletion_iff h2 a b e f hf hc).mpr hcuts
  exact hbad ⟨e, reorient src tgt a b hor e g hz hg hcg⟩

end OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1_H2_R2


