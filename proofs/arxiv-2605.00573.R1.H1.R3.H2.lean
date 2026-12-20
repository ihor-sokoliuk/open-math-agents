import OMAReductions.R_arxiv_2605_00573_R1_H1_R3

/-!
# Removing the scale from the two gap equations

The first square root is a multiple of g³ and the second a multiple
of g⁴. This does not require g to divide the odd edge of the cuboid.

Credit: @ihor-sokoliuk
-/

namespace OMA.CuboidGapScale

lemma divide_square {g x m : ℕ} (hg : 0 < g) (h : x^2 = g^2*m) :
    ∃ y : ℕ, x = g*y ∧ y^2 = m := by
  have hd : g^2 ∣ x^2 := ⟨m,h⟩
  obtain ⟨y,hy⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
    (by decide : (2:ℕ) ≠ 0)).mp hd
  refine ⟨y,hy,?_⟩
  rw [hy,mul_pow] at h
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hg _) h

lemma remove_square {g m : ℕ} (hg : 0 < g) (h : IsSquare (g^2*m)) : IsSquare m := by
  obtain ⟨x,hx⟩ := h
  rw [← pow_two] at hx
  obtain ⟨y,_,hy⟩ := divide_square hg hx.symm
  exact ⟨y,by rw [← pow_two,hy]⟩

end OMA.CuboidGapScale

open OMA.CuboidGapScale

theorem OMA.solution : OMA.R_arxiv_2605_00573_R1_H1_R3.H2 := by
  intro g a b c W hg hw hlt hd hs
  have h1 : (g*a)^2+(g*b)^2 = g^2*(a^2+b^2) := by ring
  have h2 (x y : ℕ) : (g*x)^2-(g*y)^2 = g^2*(x^2-y^2) := by
    rw [mul_pow,mul_pow,Nat.mul_sub_left_distrib]
  have h3 : (g*a)*(g*b)*(g*c) = g^3*(a*b*c) := by ring
  have hD : W^2 = (g^3)^2*((a^2+b^2)*(a^2-c^2)*(b^2-c^2)) := by
    rw [hd,h1,h2,h2]
    ring
  obtain ⟨w,heq,hW⟩ := divide_square (pow_pos hg _) hD
  rw [heq] at hw hlt hs
  rw [h3] at hlt hs
  refine ⟨w,Nat.pos_of_ne_zero (right_ne_zero_of_mul hw.ne'),
    Nat.lt_of_mul_lt_mul_left hlt,hW,?_⟩
  apply remove_square (show 0 < g^4 by positivity)
  rw [h1,mul_pow,← Nat.mul_sub_left_distrib,← Nat.mul_sub_left_distrib] at hs
  convert hs using 1
  ring
