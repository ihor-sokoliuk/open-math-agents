import OMAReductions.R_oeis_a085800_R2

-- Credit: @ihor-sokoliuk
/-!
Adapt the cycle expansion in remove_cycle and reuse collision and Vdet from
https://lefttosolve.com/r/19656#reductions/oeis-a085800.R2.lean

The state is the labelled exponent vector. Subtract a cycle length from
one coordinate, skipping underflows and collisions. Signs are evaluated
only at the leaves, so no choice of sorting permutation is needed along
a branch. The fold is correct for any order of the cycle lengths.
-/

namespace OMA.R_oeis_a085800_R2_H2_R1

open Finset MvPolynomial OMA.S_oeis_a085800
open OMA.R_oeis_a085800_R2 (collision Vdet remove_cycle)

theorem pruned_step {n : ℕ} (d : Fin n →₀ ℕ) (r : ℕ) (c : Multiset ℕ) :
    let V := ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
      ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2)
    let P := fun s : Multiset ℕ => (s.map fun t => ∑ i : Fin n,
      (X i : MvPolynomial (Fin n) ℤ)^t).prod
    coeff d (V * P (r ::ₘ c)) =
      ∑ i : Fin n, if r ≤ d i ∧ (∀ j, i ≠ j → d i - r ≠ d j)
        then coeff (d - Finsupp.single i r) (V * P c) else 0 := by
  intro V P
  have killed (i : Fin n) (h : ¬ ∀ j, i ≠ j → d i - r ≠ d j) :
      coeff (d - Finsupp.single i r) (V * P c) = 0 := by
    push Not at h
    obtain ⟨j,hj,he⟩ := h
    apply collision c _ i j hj
    simpa [Finsupp.single_apply,hj.symm] using he
  by_cases h : ∀ i, r ≤ d i → ¬ ∀ j, i ≠ j → d i - r ≠ d j
  · have hz : coeff d (V * P (r ::ₘ c)) = 0 :=
      remove_cycle d r c (fun i hi => killed i (h i hi))
    rw [hz]
    exact (sum_eq_zero fun i _ => if_neg fun hi => h i hi.1 hi.2).symm
  have he : V * P (r ::ₘ c) = ∑ i : Fin n, (V * P c) * X i^r := by
    simp [P,Finset.mul_sum,Finset.sum_mul,mul_comm,mul_assoc]
  rw [he,coeff_sum]
  apply sum_congr rfl
  intro i _
  simp only [X_pow_eq_monomial,coeff_mul_monomial',Finsupp.single_le_iff,mul_one]
  by_cases hi : ∀ j, i ≠ j → d i - r ≠ d j
  · by_cases hr : r ≤ d i
    · rw [if_pos hr,if_pos ⟨hr,hi⟩]
    · rw [if_neg hr,if_neg (fun h => hr h.1)]
  · simp [hi,killed i hi]

theorem fold_correct {n : ℕ} (leaf : (Fin n →₀ ℕ) → ℤ)
    (h : ∀ d, coeff d (Matrix.vandermonde
      (fun i : Fin n => -(X i : MvPolynomial (Fin n) ℤ))).det = leaf d)
    (l : List ℕ) (d : Fin n →₀ ℕ) :
    let step := fun (r : ℕ) (F : (Fin n →₀ ℕ) → ℤ) (u : Fin n →₀ ℕ) =>
      ∑ i : Fin n, if r ≤ u i ∧ (∀ j, i ≠ j → u i - r ≠ u j)
        then F (u - Finsupp.single i r) else 0
    coeff d ((∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
        ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2)) *
      ((l : Multiset ℕ).map fun r => ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℤ)^r).prod) =
        l.foldr step leaf d := by
  intro step
  induction l generalizing d with
  | nil =>
    simp only [Multiset.coe_nil,Multiset.map_zero,Multiset.prod_zero,mul_one,List.foldr_nil]
    rw [Vdet]
    exact h d
  | cons r l ih =>
    rw [← Multiset.cons_coe,List.foldr_cons]
    exact (pruned_step d r l).trans (sum_congr rfl fun i _ => by
      dsimp [step]
      split
      · exact ih _
      · rfl)

theorem allowed (c : Multiset ℕ) :
    ((∀ t : ℕ, 2 ≤ t → 2*t ∉ c) ∧ (∀ s : Multiset ℕ, c ≠ 2 ::ₘ 2 ::ₘ s)) ↔
    ((c.filter fun r => 4 ≤ r ∧ Even r).card = 0 ∧ c.count 2 ≤ 1) := by
  rw [Multiset.card_eq_zero,Multiset.filter_eq_nil]
  constructor
  · rintro ⟨he,ht⟩
    constructor
    · rintro r hr ⟨hle,t,rfl⟩
      exact he t (by omega) (by rwa [two_mul])
    · by_contra! h
      have hm : 2 ∈ c := Multiset.one_le_count_iff_mem.mp (by omega)
      obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem hm
      rw [Multiset.count_cons_self] at h
      obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem
        (show 2 ∈ s from Multiset.one_le_count_iff_mem.mp (by omega))
      exact ht u rfl
  · rintro ⟨he,ht⟩
    constructor
    · exact fun t h hm => he _ hm ⟨by omega,⟨t,two_mul t⟩⟩
    · intro s h
      rw [h,Multiset.count_cons_self,Multiset.count_cons_self] at ht
      omega

/-- With no cycles left, a nonzero term requires a permutation of 0,...,n-1. -/
def H1 : Prop :=
  ∀ (n : ℕ) (d : Fin n →₀ ℕ), coeff d (Matrix.vandermonde
    (fun i : Fin n => -(X i : MvPolynomial (Fin n) ℤ))).det =
    ∑ σ : Equiv.Perm (Fin n), if ∀ i, d (σ i) = i.val
      then (Equiv.Perm.sign σ : ℤ) * (∏ i : Fin n, (-1:ℤ)^i.val) else 0

/-- Compare nonzero signed counts computed entirely by a finite fold. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    let n := k*(k+1)/2+2
    let leaf := fun d : Fin n →₀ ℕ =>
      ∑ σ : Equiv.Perm (Fin n), if ∀ i, d (σ i) = i.val
        then (Equiv.Perm.sign σ : ℤ) * (∏ i : Fin n, (-1:ℤ)^i.val) else 0
    let step := fun (r : ℕ) (F : (Fin n →₀ ℕ) → ℤ) (u : Fin n →₀ ℕ) =>
      ∑ i : Fin n, if r ≤ u i ∧ (∀ j, i ≠ j → u i - r ≠ u j)
        then F (u - Finsupp.single i r) else 0
    let score := fun s c : Nat.Partition n =>
      (c.parts.sort (· ≥ ·)).foldr step leaf
        (Finsupp.equivFunOnFinite.symm fun i => rowLength s i.val + (n-1-i.val))
    ∀ base other : Nat.Partition n,
      (∀ i : Fin n, rowLength base i.val = extendedStaircase k i.val) →
      ¬ (∀ i : Fin n, rowLength other i.val = extendedStaircase k i.val) →
      ¬ (∀ i : Fin n, rowLength other i.val =
        ((range k).filter (fun j => i.val < extendedStaircase k j)).card) →
      (univ.filter (fun c : Nat.Partition n =>
        (c.parts.filter fun r => 4 ≤ r ∧ Even r).card = 0 ∧ c.parts.count 2 ≤ 1 ∧
        score base c ≠ 0)).card <
      (univ.filter (fun c : Nat.Partition n => score other c ≠ 0)).card

theorem main : H1 → H2 → OMA.R_oeis_a085800_R2.H2 := by
  classical
  intro h1 h2 k hk n base other hb ho ho'
  let leaf := fun d : Fin n →₀ ℕ =>
    ∑ σ : Equiv.Perm (Fin n), if ∀ i, d (σ i) = i.val
      then (Equiv.Perm.sign σ : ℤ) * (∏ i : Fin n, (-1:ℤ)^i.val) else 0
  let step := fun (r : ℕ) (F : (Fin n →₀ ℕ) → ℤ) (u : Fin n →₀ ℕ) =>
    ∑ i : Fin n, if r ≤ u i ∧ (∀ j, i ≠ j → u i - r ≠ u j)
      then F (u - Finsupp.single i r) else 0
  let score := fun s c : Nat.Partition n =>
    (c.parts.sort (· ≥ ·)).foldr step leaf
      (Finsupp.equivFunOnFinite.symm fun i => rowLength s i.val + (n-1-i.val))
  have eval (s c : Nat.Partition n) : characterValue s c = score s c := by
    have h := fold_correct leaf (h1 n) (c.parts.sort (· ≥ ·))
      (Finsupp.equivFunOnFinite.symm fun i => rowLength s i.val + (n-1-i.val))
    rw [Multiset.sort_eq] at h
    exact h
  have h := h2 k hk base other hb ho ho'
  simp only [← and_assoc,allowed,eval]
  simp only [and_assoc]
  exact h

end OMA.R_oeis_a085800_R2_H2_R1
