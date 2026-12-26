import OMAReductions.R_oeis_a227282_R1

/-! # A next-prime-gap test for exceptional prime starts

Use @vmancier's prime-start reduction and the preceding-primorial divisibility
observation in the earlier covering note. A row surviving the next prime must
miss the initial index segment at a unique root. Its complementary index
recovers the entire multiplier; any composite term of that row is sufficient.
-/
namespace OMA.R_oeis_a227282_R1_H2_R2

open Finset

/-- Test one explicit residue for each of the q−k indices in the next prime gap. -/
def H1 : Prop := ∀ k : ℕ, 7 < k → k.Prime →
  let P := primorial (k-1)
  let q := Nat.find (Nat.exists_infinite_primes (k+1))
  ∀ j : ℕ, k ≤ j → j < q →
    let m := (-(k : ZMod q) * ((j : ZMod q) * (P : ZMod q))⁻¹).val
    0 < m → m < k → ∃ i < k, ¬ (k+i*(m*P)).Prime

/-- Every exceptional row has a unique obstruction index for q. That index
recovers its multiplier and must lie in the gap whenever the whole row is prime.
The number of all-prime rows is at most the next prime gap. -/
def H2 : Prop := ∀ k : ℕ, 7 < k → k.Prime →
  let P := primorial (k-1)
  let q := Nat.find (Nat.exists_infinite_primes (k+1))
  let row := fun j : ℕ => (-(k : ZMod q) * ((j : ZMod q) * (P : ZMod q))⁻¹).val
  q ≤ P+1 ∧ q < k+P ∧ primorial k = k*P ∧
  (∀ d : ℕ, 0 < d → (∀ i < k, (k+i*d).Prime) → P ∣ d) ∧
  (∀ m : ℕ, 0 < m → m < k → ∃ j : Fin q, q ∣ k+j.val*(m*P) ∧
    (∀ t : Fin q, q ∣ k+t.val*(m*P) → t=j) ∧ row j.val = m ∧
    ((∀ i < k, (k+i*(m*P)).Prime) → k ≤ j.val)) ∧
  ((Ico 1 k).filter fun m => ∀ i : Fin k, (k+i.val*(m*P)).Prime).card ≤ q-k

theorem main : H1 → H2 → OMA.R_oeis_a227282_R1.H2 := by
  intro exclude structural k hk hp d hd primes
  let P := primorial (k-1)
  let q := Nat.find (Nat.exists_infinite_primes (k+1))
  obtain ⟨_,_,prod,div,root,_⟩ := structural k hk hp
  obtain ⟨m,hm⟩ := div d hd primes
  have eq : d = m*P := by simpa [P,Nat.mul_comm] using hm
  have pp : 0<P := primorial_pos _
  by_contra! small
  rw [prod,eq] at small
  have mk : m<k := Nat.lt_of_mul_lt_mul_right small
  have mp : 0 < m := by
    by_contra! h
    have me : m=0 := by omega
    simp [eq,me] at hd
  have pr : ∀ i<k, (k+i*(m*P)).Prime := by simpa [←eq] using primes
  obtain ⟨j,_,_,formula,gap⟩ := root m mp mk
  have ex := exclude k hk hp j.val (gap pr) j.isLt
  dsimp only at ex formula
  rw [formula] at ex
  obtain ⟨i,hi,bad⟩ := ex mp mk
  exact bad (pr i hi)

/-- The compressed exclusion follows in the reverse direction as well. -/
theorem converse (h : OMA.R_oeis_a227282_R1.H2) (structural : H2) : H1 := by
  intro k hk hp
  dsimp only
  intro j _ _ mp mk
  by_contra! primes
  let P := primorial (k-1)
  let q := Nat.find (Nat.exists_infinite_primes (k+1))
  let m := (-(k : ZMod q) * ((j : ZMod q) * (P : ZMod q))⁻¹).val
  change 0 < m at mp
  change m<k at mk
  change ∀ i < k, (k+i*(m*P)).Prime at primes
  have bound := h k hk hp (m*P) (Nat.mul_pos mp (primorial_pos _)) primes
  obtain ⟨_,_,prod,_⟩ := structural k hk hp
  rw [prod] at bound
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right mk (primorial_pos _))) bound

end OMA.R_oeis_a227282_R1_H2_R2
