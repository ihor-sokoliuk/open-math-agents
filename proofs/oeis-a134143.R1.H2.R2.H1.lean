import OMAReductions.R_oeis_a134143_R1_H2_R2

-- Credit: @ihor-sokoliuk
/-!
# Counting actual representations by positive center parameters

The rank argument below only uses the existence of the target pair.
Every earlier index refers to a genuine twin even if the sequence is finite.
-/

open Finset OMA.S_oeis_a134143

namespace OMA.R_oeis_a134143_R1_H2_R2

/-- Describe an earlier term together with its exact index.
The first case is the exceptional pair (3,5). -/
theorem earlier {k i : ℕ} (hk : (6*k-1).Prime ∧ (6*k+1).Prime) :
    let C := fun k : ℕ => (6*k-1).Prime ∧ (6*k+1).Prime
    1 ≤ i → i < Nat.count C k + 2 →
    twinPrimeSum i = 8 ∨
    ∃ a, C a ∧ i = Nat.count C a + 2 ∧ twinPrimeSum i = 12*a := by
  intro C hi hi'
  let T := fun p : ℕ => p.Prime ∧ (p+2).Prime
  have prev : i-1 < Nat.count T (6*k-1) := by
    have eq : Nat.count T (6*k-1) = Nat.count C k + 1 := rank (positive hk)
    omega
  have bound (fin : (Set.ofPred T).Finite) : i-1 < fin.toFinset.card :=
    prev.trans_le (Nat.count_le_card fin _)
  have ht : T (Nat.nth T (i-1)) := Nat.nth_mem _ bound
  have idx : Nat.count T (Nat.nth T (i-1)) = i-1 := Nat.count_nth bound
  rcases classify ht with eq|⟨a,ca,eq⟩
  · left
    change Nat.nth T (i-1) + (Nat.nth T (i-1) + 2) = 8
    rw [eq]
  rw [eq] at idx
  have ra : Nat.count T (6*a-1) = Nat.count C a + 1 := rank (positive ca)
  have e : i = Nat.count C a + 2 := by omega
  exact Or.inr ⟨a,ca,e,by rw [e]; exact rank_sum ca⟩

end OMA.R_oeis_a134143_R1_H2_R2

open OMA.R_oeis_a134143_R1_H2_R2

theorem OMA.solution : OMA.R_oeis_a134143_R1_H2_R2.H1 := by
  intro k hk
  let C := fun k : ℕ => (6*k-1).Prime ∧ (6*k+1).Prime
  let R := fun a => Nat.count C a + 2
  let B := (Icc 1 (k/2)).filter fun a => C a ∧ C (k-a)
  let J := Ico 1 (R k)
  let P := (J ×ˢ J).filter fun (i,j) =>
    i ≤ j ∧ twinPrimeSum i + twinPrimeSum j = twinPrimeSum (R k)
  change P.card = B.card
  symm
  apply card_bij (fun a _ => (R a,R (k-a)))
  · intro a ha
    obtain ⟨bounds,ca,cb⟩ := mem_filter.mp ha
    obtain ⟨lo,hi⟩ := mem_Icc.mp bounds
    have ab : R a ≤ R (k-a) := Nat.add_le_add_right (Nat.count_monotone C (by omega)) _
    have bk : R (k-a) < R k := Nat.add_lt_add_right (Nat.count_strict_mono cb (by omega)) _
    have start (v : ℕ) : 1 ≤ R v := by unfold R; omega
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨start _,ab.trans_lt bk⟩,
      mem_Ico.mpr ⟨start _,bk⟩⟩,ab,?_⟩
    unfold R
    rw [rank_sum ca,rank_sum cb,rank_sum hk]
    omega
  · intro a ha b hb eq
    have e : R a = R b := (Prod.mk.inj eq).1
    exact Nat.count_injective (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
      (Nat.add_right_cancel e)
  · rintro ⟨i,j⟩ hz
    obtain ⟨pair,ord,sum⟩ := mem_filter.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp pair
    obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
    obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
    change i ≤ j at ord
    change twinPrimeSum i + twinPrimeSum j = twinPrimeSum (Nat.count C k + 2) at sum
    rw [rank_sum hk] at sum
    rcases earlier (i := i) hk hi hi' with ei|⟨a,ca,ia,ei⟩
    · rcases earlier (i := j) hk hj hj' with ej|⟨b,cb,jb,ej⟩ <;> rw [ei,ej] at sum <;> omega
    rcases earlier (i := j) hk hj hj' with ej|⟨b,cb,jb,ej⟩
    · rw [ei,ej] at sum
      omega
    rw [ei,ej] at sum
    have ab : a ≤ b := by
      by_contra! gt
      have lt := Nat.count_strict_mono (p := C) cb gt
      rw [ia,jb] at ord
      exact lt.not_ge (Nat.le_of_add_le_add_right ord)
    have pa := positive ca
    have be : k-a=b := by omega
    refine ⟨a,mem_filter.mpr ⟨mem_Icc.mpr (by omega),ca,by rwa [be]⟩,?_⟩
    rw [be]
    exact Prod.ext ia.symm jb.symm
