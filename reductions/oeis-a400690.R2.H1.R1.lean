import OMAReductions.R_oeis_a400690_R2

/-! # The finite wheel of admissible twenty-cell sign patterns

The twenty-cell model, cutoff and starting residues are due to @ordinarybob.
Here a Boolean sign selects an offset 5 or 7 relative to the preceding block.
-/
namespace OMA.R_oeis_a400690_R2_H1_R1

/-- Find one specialization that survives the remaining divisors up to the square-root bound. -/
def H1 : Prop :=
  ∃ (s : Fin 20 → Bool) (a : Fin 1616615) (t : ℕ),
  let j := 1616615*t + a.val
  let D := fun i : Fin 20 => 6*i.val + (if s i then 7 else 5)
  1000000 < j+1 ∧ 2 ≤ (j+1)%35 ∧ (j+1)%35 ≤ 14 ∧
  (∀ q ∈ ([5,7,11,13,17,19] : List ℕ), ∀ i, ¬ q ∣ 6*a.val+D i) ∧
  ∀ q : ℕ, q.Prime → 19 < q → q^2 ≤ 6*j+121 → ∀ i, ¬ q ∣ 6*j+D i

/-- The CRT classification of sign patterns, the number of free positions after
5 and 7, and the exact remaining sieve for any specialization of a wheel class. -/
def H2 : Prop :=
  let Q := 1616615
  let P : List ℕ := [5,7,11,13,17,19]
  let D := fun (s : Fin 20 → Bool) (i : Fin 20) => 6*i.val + (if s i then 7 else 5)
  (∀ s, (∀ q : ℕ, q.Prime → ∃ j : ℕ, ∀ i, ¬ q ∣ 6*j+D s i) ↔
    ∃ a : Fin Q, ∀ q ∈ P, ∀ i, ¬ q ∣ 6*a.val+D s i) ∧
  (∀ r : Fin 35, 2 ≤ r.val → r.val ≤ 14 →
    (Finset.univ.filter (fun i : Fin 20 =>
      (6*(r.val+i.val)-1)%5 ≠ 0 ∧ (6*(r.val+i.val)-1)%7 ≠ 0 ∧
      (6*(r.val+i.val)+1)%5 ≠ 0 ∧ (6*(r.val+i.val)+1)%7 ≠ 0)).card ≤ 8) ∧
  ∀ (s : Fin 20 → Bool) (a : Fin Q) (t : ℕ),
    let j := Q*t + a.val
    1000000 < j+1 → (∀ q ∈ P, ∀ i, ¬ q ∣ 6*a.val+D s i) →
    ((∀ i, (6*j+D s i).Prime) ↔
     ∀ q : ℕ, q.Prime → 19 < q → q^2 ≤ 6*j+121 → ∀ i, ¬ q ∣ 6*j+D s i)

theorem main : H1 → H2 → OMA.R_oeis_a400690_R2.H1 := by
  rintro ⟨s,a,t,large,lo,hi,wheel,tail⟩ classified
  let j := 1616615*t+a.val
  have allp := ((classified.2.2 s a t large wheel).mpr tail)
  refine ⟨j+1,large,lo,hi,?_⟩
  intro z l u
  let i : Fin 20 := ⟨z-(j+1),by omega⟩
  have iz : i.val+j+1=z := by dsimp [i]; omega
  have hp := allp i
  change (6*j+(6*i.val+(if s i then 7 else 5))).Prime at hp
  cases e : s i <;> simp [e] at hp
  · left; convert hp using 1 <;> omega
  · right; convert hp using 1 <;> omega

end OMA.R_oeis_a400690_R2_H1_R1
