import OMAReductions.R_oeis_a113576_R1_H2_R1

-- Credit: @ihor-sokoliuk
open Finset OMA.R_oeis_a113576_R1_H2_R1
open scoped Classical

/-- The exceptional-set bound holds at all digit lengths. -/
theorem OMA.solution : OMA.R_oeis_a113576_R1_H2_R1.H2 := by
  intro L
  let A : ℕ := 10^((L+2)/3)
  let B := (range (A/4)) ×ˢ (range (2*L))
  let f (z : ℕ × ℕ) := (4*z.1+3)^(2*z.2+1)
  have sub : ((range (10^L)).filter fun x => IsPrimePow x ∧ ¬x.Prime ∧ x%4=3) ⊆ B.image f := by
    intro x hx
    obtain ⟨xlt,hp,hn,hm⟩ := mem_filter.mp hx
    have hlt := mem_range.mp xlt
    obtain ⟨q,k,hq,k3,q3,ko,e⟩ := proper_power_parameters hp hn hm
    have cube : 10^L ≤ A^3 := by
      dsimp [A]; rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have qlt : q < A := by
      by_contra! qb
      have c := Nat.pow_le_pow_left qb 3
      have d := Nat.pow_le_pow_right hq.pos k3
      omega
    have len : 10^L ≤ 2^(4*L) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) L
    have exp : k < 4*L := by
      have lower := Nat.pow_le_pow_left hq.two_le k
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lower.trans_lt (e ▸ hlt.trans_le len))
    refine mem_image.mpr ⟨(q/4,k/2),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩
    change (4*(q/4)+3)^(2*(k/2)+1)=x
    rwa [show 4*(q/4)+3=q by omega,show 2*(k/2)+1=k by omega]
  calc
    _ ≤ (B.image f).card := card_le_card sub
    _ ≤ B.card := card_image_le
    _ = _ := by simp [B,A]
