import OMAReductions.R_oeis_a281977_R1_H2_R1

-- Credit: @ihor-sokoliuk
open OMA.R_oeis_a281977_R1_H2_R1
open scoped Classical

theorem OMA.solution : OMA.R_oeis_a281977_R1_H2_R1.H2 := by
  intro S h w hw cone square
  let c := h-2*w
  let T := 2*(S-w^2)-c^2
  let t := Int.sqrt T
  have tpos : 0 ≤ t := Int.sqrt_nonneg _
  have rr : t^2=T := by
    rw [pow_two]
    apply (Int.exists_mul_self T).mp
    obtain ⟨k,e⟩ := square
    exact ⟨k,e.symm⟩
  have tt : t^2+c^2=2*(S-w^2) := by dsimp [T] at rr; omega
  have ct : c^2 ≤ t^2 := by dsimp [c] at *; nlinarith
  have le : -t ≤ c ∧ c ≤ t := by
    have ac : |c| ≤ |t| := (sq_le_sq).mp ct
    rw [abs_of_nonneg tpos,abs_le] at ac
    exact ac
  have modtwo (a : ℤ) : a^2%2=a%2 := by
    rw [pow_two,Int.mul_emod]; have e : a%2=0 ∨ a%2=1 := by omega
    rcases e with e|e <;> rw [e] <;> decide
  have p := modtwo t
  have q := modtwo c
  let Y := (t-c)/2
  let Z := (t+c)/2
  have Y0 : 0 ≤ Y := by dsimp [Y]; omega
  have Z0 : 0 ≤ Z := by dsimp [Z]; omega
  have sum : Y+Z=t := by dsimp [Y,Z]; omega
  have dif : Z-Y=c := by dsimp [Y,Z]; omega
  refine ⟨Y.toNat,Z.toNat,?_,?_⟩
  · rw [Int.toNat_of_nonneg Y0,Int.toNat_of_nonneg Z0]
    rw [←sum,←dif] at tt
    nlinarith only [tt]
  · rw [Int.toNat_of_nonneg Y0,Int.toNat_of_nonneg Z0]; dsimp [c] at dif; omega
