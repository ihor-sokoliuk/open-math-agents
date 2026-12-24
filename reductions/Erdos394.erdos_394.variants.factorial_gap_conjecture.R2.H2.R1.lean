import OMAReductions.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R2

/-!
# Removing the second factorial-gap diagonal

For every n ≥ 3 the second diagonal has a positive first hit with quotient
missed by its row offset. In fact the offset m satisfies 2m<n!. The first
child retains just the simultaneous conditions for 3≤k<n, and the second
child proves the removed edge for every n. The k-th binomial normalization
and the first-hit formulation follow the parent reduction.
-/
namespace OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R2_H2_R1

/-- The remaining simultaneous diagonals. -/
def H1 : Prop := ∀ N : ℕ, ∃ n ≥ N, ∀ k : ℕ, 3 ≤ k → k < n →
  ∃ m q : ℕ, 0 < m ∧ (m+k-1).choose k = (n.factorial / k.factorial)*q ∧
    (∀ u : ℕ, 0 < u → u < m → ¬ n.factorial / k.factorial ∣ (u+k-1).choose k) ∧ ¬m∣q

/-- An unconditional strict half-modulus bound at the first hit on k=2. -/
def H2 : Prop := ∀ n : ℕ, 3≤n →
  ∃ m q : ℕ, 0 < m ∧ 2*m<n.factorial ∧ (m+2-1).choose 2 = (n.factorial / 2)*q ∧
    (∀ u : ℕ, 0 < u → u < m → ¬ n.factorial / 2 ∣ (u+2-1).choose 2) ∧ ¬m∣q

theorem main : H1 → H2 → OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R2.H2 := by
  intro large two N
  obtain ⟨n,hn,rows⟩ := large N
  refine ⟨n,hn,?_⟩
  intro k hk kn
  by_cases eqn : k=2
  · subst k
    obtain ⟨m,q,hm,_,eqn,minimal,miss⟩ := two n (by omega)
    exact ⟨m,q,hm,eqn,minimal,miss⟩
  · exact rows k (by omega) kn

end OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R2_H2_R1
