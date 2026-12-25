import OMAReductions.R_oeis_a306698_R1_H2_R1
import Mathlib.Tactic

/-!
# Finite early barriers for the class-one subsequence

Following the team's notes on fresh three-step descents and late moving
targets, restrict the unresolved visit condition to a computable finite
prefix filter. No unbounded search for a later occurrence of x+3 is
needed to decide whether a candidate x passes that filter.
-/
namespace OMA.R_oeis_a306698_R1_H2_R1_H2_R1
open OMA.S_oeis_a306698

/-- A finite prefix exhibits the successor early and lacks the target.
Only such barriers require a later diagonal visit at a multiple of three. -/
def H1 : Prop := ∀ k : ℕ, let x := 3*k+1
  (∃ i : ℕ, i+3 ≤ x ∧ sequence i=x+3) →
  x ∉ (state x).2 →
  ∃ n : ℕ, x ≤ n ∧ n%3=0 ∧ sequence n=2*(n+1)+x

/-- Unconditional cofinality, early-successor obstruction, and exact
late-hit criterion under the finite history guard. -/
def H2 : Prop :=
  (∀ B : ℕ, ∃ k : ℕ, B<k ∧ 3*k+1 ∈ Set.range sequence) ∧
  (∀ k : ℕ, let x := 3*k+1
    x ∉ Set.range sequence → x+3 ∈ Set.range sequence →
      (∃ i : ℕ, i+3 ≤ x ∧ sequence i=x+3) ∧ x ∉ (state x).2) ∧
  (∀ k : ℕ, let x := 3*k+1
    x ∉ (state x).2 →
      (x ∈ Set.range sequence ↔ ∃ n : ℕ, x ≤ n ∧ n%3=0 ∧ sequence n=2*(n+1)+x))

/-- Between any missing index and some higher hit there is an adjacent
missing/hit pair, witnessed by the least higher hit. -/
theorem first_frontier {P : ℕ → Prop} {k : ℕ} (hk : ¬P k)
    (hh : ∃ j, k<j ∧ P j) : ∃ b, k ≤ b ∧ ¬P b ∧ P (b+1) := by
  classical
  let j := Nat.find hh
  have hj : k<j ∧ P j := Nat.find_spec hh
  refine ⟨j-1,by omega,?_,by simpa [Nat.sub_add_cancel (show 1 ≤ j by omega)] using hj.2⟩
  intro hb
  by_cases he : j-1=k
  · exact hk (he ▸ hb)
  · exact (Nat.find_min hh (show j-1<j by omega)) ⟨by omega,hb⟩

theorem main : H1 → H2 → OMA.R_oeis_a306698_R1_H2_R1.H2 := by
  intro repair cert k
  by_contra hmiss
  obtain ⟨high,early,late⟩ := cert
  obtain ⟨b,_,hm,hnext⟩ := first_frontier (P:=fun i => 3*i+1 ∈ Set.range sequence) hmiss (high k)
  let x := 3*b+1
  change x ∉ Set.range sequence at hm
  have hsucc : x+3 ∈ Set.range sequence := by convert hnext using 1; dsimp [x]; omega
  obtain ⟨w,hn⟩ := early b hm hsucc
  exact hm ((late b hn).mpr (repair b w hn))

end OMA.R_oeis_a306698_R1_H2_R1_H2_R1
