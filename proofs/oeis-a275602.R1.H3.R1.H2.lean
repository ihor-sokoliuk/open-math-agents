import OMAReductions.R_oeis_a275602_R1_H3_R1

/-!
# Greedy opportunities for a missed value

A positive missed target that passes the prime and history tests witnesses
nonemptiness of the candidate set. The least choice therefore satisfies
both tests, and is strictly smaller than the target. Distinct stages
consume distinct values. A prime concatenation of positive integers
forces the last digit to be one of 1, 3, 7 and 9.
-/
-- Credit: @ihor-sokoliuk

open Finset OMA.S_oeis_a275602 OMA.R_oeis_a275602_R1_H3_R1

theorem OMA.prime_ending {d y : ℕ} (hd : 0 < d) (hy : 0 < y)
    (hp : Nat.Prime (cat d y)) : Odd y ∧ y % 10 ≠ 5 := by
  let t := d * 10 ^ (Nat.digits 10 y).length
  have hlen : (Nat.digits 10 y).length ≠ 0 := by
    have h := Nat.lt_base_pow_length_digits (m := y) (by decide : 1 < (10:ℕ))
    intro he
    rw [he, pow_zero] at h
    omega
  have ht : 10 ∣ t := dvd_mul_of_dvd_right (dvd_pow dvd_rfl hlen) d
  have hl : 10 ≤ t := Nat.le_of_dvd (by unfold t; positivity) ht
  change Nat.Prime (t+y) at hp
  have h₂ : ¬ 2 ∣ t+y := by
    intro hh
    have := (Nat.dvd_prime hp).mp hh
    omega
  have h₅ : ¬ 5 ∣ t+y := by
    intro hh
    have := (Nat.dvd_prime hp).mp hh
    omega
  rw [Nat.odd_iff]
  omega

theorem OMA.solution : OMA.R_oeis_a275602_R1_H3_R1.H2 := by
  intro m s hp miss S hS
  have hchosen (i : ℕ) (hi : i ∈ S) :
      let y := «next» (terms i)
      0 < y ∧ y < m ∧ y ∉ terms i ∧ Odd y ∧ y % 10 ≠ 5 := by
    let A : Set ℕ := {x | 0 < x ∧ x ∉ terms i ∧
      Nat.Prime (cat (Nat.dist ((terms i).headD 0) x) x) ∧
      cat (Nat.dist ((terms i).headD 0) x) x ∉ used (terms i)}
    have hm := (hS i hi).2
    rw [stage] at hm
    have hma : m ∈ A := ⟨hp, miss i, hm⟩
    have hs : sInf A ∈ A := Nat.sInf_mem ⟨m, hma⟩
    let y := «next» (terms i)
    have hy : 0 < y := hs.1
    have hu : y ∉ terms i := hs.2.1
    have hle : y ≤ m := Nat.sInf_le hma
    have hne : y ≠ m := by
      intro he
      apply miss (i+1)
      rw [terms, List.mem_cons]
      exact Or.inl he.symm
    have hd : 0 < Nat.dist ((terms i).headD 0) y := by
      have hh : (terms i).headD 0 ≠ y := fun h => hu (h ▸ head_mem i)
      unfold Nat.dist
      omega
    exact ⟨hy, lt_of_le_of_ne hle hne, hu, OMA.prime_ending hd hy hs.2.2.1⟩
  apply card_le_card_of_injOn (fun i => «next» (terms i)) _
    (positive_injective S (fun i hi => (hchosen i hi).1))
  intro i hi
  obtain ⟨hy, hlt, hu, ho, h₅⟩ := hchosen i hi
  have hne : «next» (terms i) ≠ 1 := by
    intro he
    apply hu
    rw [he]
    exact history (Nat.zero_le i) (by simp [terms])
  have hgt : 1 < «next» (terms i) := by omega
  exact mem_filter.mpr ⟨mem_range.mpr hlt, hgt, ho, h₅, fun h =>
    hu (history (hS i hi).1 h)⟩

