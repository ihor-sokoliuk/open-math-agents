import OMAReductions.R_oeis_a233390_R1_H2_R2

-- Credit: @ihor-sokoliuk
open OMA.S_oeis_a233390 OMA.R_oeis_a233390_R1_H2_R2 Finset
open scoped Classical

theorem OMA.solution : OMA.R_oeis_a233390_R1_H2_R2.H1 := by
  intro N
  let s := (24*N+1).sqrt
  let a : ℕ := (s-1)/6
  let b : ℕ := (s+1)/6
  let J : Finset ℤ := Icc (-(a : ℤ)) (b : ℤ)
  let E := (Icc 1 N).filter fun m => Even (q m)
  have memJ (m : ℕ) : m ∈ J.image pentagonal ↔ m ≤ N ∧ m ∈ Set.range pentagonal := by
    constructor
    · rintro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact ⟨(pentagonal_bounds N z).mpr (mem_Icc.mp hz),⟨z,rfl⟩⟩
    · rintro ⟨hm,z,rfl⟩
      exact mem_image.mpr ⟨z,mem_Icc.mpr ((pentagonal_bounds N z).mp hm),rfl⟩
  have un : E ∪ J.image pentagonal = Icc 0 N := by
    ext m
    simp only [E,mem_union,mem_filter,mem_Icc,zero_le,true_and,memJ,q_even_iff]
    have h0 : (0 : ℕ) ∈ Set.range pentagonal := ⟨0,by decide⟩
    by_cases h : m ∈ Set.range pentagonal
    · simp [h]
    · have : m≠0 := fun he => h (he ▸ h0)
      simp [h]; omega
  have dis : Disjoint E (J.image pentagonal) := by
    apply disjoint_left.mpr
    intro m he hj
    exact (q_even_iff m).mp (mem_filter.mp he).2 ((memJ m).mp hj).2
  have cnt := congrArg card un
  rw [card_union_of_disjoint dis,card_image_of_injective _ pentagonal_injective,
    Nat.card_Icc] at cnt
  have cj : (J.card : ℤ) = b+1-(-(a : ℤ)) := Int.card_Icc_of_le (-(a : ℤ)) (b : ℤ) (by omega)
  change E.card + (b+a) = N
  omega
