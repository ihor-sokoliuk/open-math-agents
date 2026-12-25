import OMAReductions.R_oeis_a081237_R1_H1_R2

/-!
# A finite upper bound for the nonsquarefree count

For 4 and 9 we subtract the overlap at 36. Next charge 25 and 49,
then all odd squares starting with 121. The last sum telescopes
using (2i+11)² ≥ 4(i+5)(i+6), with no rounding loss in the tail.
-/
-- Credit: @ihor-sokoliuk

open Finset

theorem OMA.solution : OMA.R_oeis_a081237_R1_H1_R2.H2 := by
  intro x
  let d (i : ℕ) := 2*i+11
  let M (r : ℕ) := (Ioc 0 x).filter (fun a => r ∣ a)
  have cnt (r : ℕ) : (M r).card = x / r := Nat.Ioc_filter_dvd_card_eq_div x r
  have first : 3 * (M 4 ∪ M 9).card ≤ x + 2 := by
    have sub : M 36 ⊆ M 4 ∩ M 9 := by
      intro a ha
      obtain ⟨h,h36⟩ := mem_filter.mp ha
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨h,dvd_trans (by decide : 4 ∣ 36) h36⟩,
        mem_filter.mpr ⟨h,dvd_trans (by decide : 9 ∣ 36) h36⟩⟩
    have a := card_le_card sub
    have b := card_union_add_card_inter (M 4) (M 9)
    rw [cnt] at a
    rw [cnt, cnt] at b
    omega
  let v (i : ℕ) := x / (d i * d i)
  have telescoping (m : ℕ) :
      20 * (m+5) * (∑ i ∈ range m, v i) ≤ m*x := by
    induction m with
    | zero => simp
    | succ m ih =>
      have step : 4 * (m+5) * (m+6) * v m ≤ x := by
        calc
          _ ≤ (d m * d m) * v m := by
            apply Nat.mul_le_mul_right
            dsimp only [d]
            nlinarith
          _ ≤ x := Nat.mul_div_le x (d m * d m)
      rw [sum_range_succ]
      apply Nat.le_of_mul_le_mul_left _ (show 0 < m+5 by omega)
      calc
        _ = (m+6) * (20 * (m+5) * (∑ i ∈ range m, v i)) +
            5 * (4 * (m+5) * (m+6) * v m) := by ring
        _ ≤ (m+6) * (m*x) + 5*x :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_left _ step)
        _ = _ := by ring
  let U := (range x).biUnion (fun i => M (d i * d i))
  have tail : 20 * U.card ≤ x := by
    have u : U.card ≤ ∑ i ∈ range x, v i := by
      refine card_biUnion_le.trans ?_
      exact sum_le_sum (fun i _ => (cnt (d i * d i)).le)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < x+5 by omega)
    calc
      _ = 20*(x+5)*U.card := by ring
      _ ≤ 20*(x+5)*(∑ i ∈ range x, v i) := Nat.mul_le_mul_left _ u
      _ ≤ x*x := telescoping x
      _ ≤ (x+5)*x := Nat.mul_le_mul_right _ (by omega)
  have cover : ((Ioc 0 x).filter (fun a => ¬ Squarefree a)) ⊆
      ((M 4 ∪ M 9) ∪ (M 25 ∪ M 49)) ∪ U := by
    intro a ha
    obtain ⟨hx,hbad⟩ := mem_filter.mp ha
    rw [Nat.squarefree_iff_prime_squarefree] at hbad
    push Not at hbad
    obtain ⟨p,hp,hdiv⟩ := hbad
    by_cases small : p < 11
    · have cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
        interval_cases p <;> first | decide | norm_num at hp
      apply mem_union_left
      rcases cases with rfl | rfl | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hdiv⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hdiv⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx,hdiv⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hx,hdiv⟩))
    · obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
      have lim := Nat.le_of_dvd (mem_Ioc.mp hx).1 (dvd_trans (dvd_mul_right p p) hdiv)
      have hi := (mem_Ioc.mp hx).2
      have eq : d (j-5) = p := by dsimp only [d]; omega
      apply mem_union_right
      refine mem_biUnion.mpr ⟨j-5, mem_range.mpr (by omega), ?_⟩
      rw [eq]
      exact mem_filter.mpr ⟨hx,hdiv⟩
  have total := (card_le_card cover).trans (card_union_le _ _)
  have split := card_union_le (M 4 ∪ M 9) (M 25 ∪ M 49)
  have mid := card_union_le (M 25) (M 49)
  rw [cnt, cnt] at mid
  have rest : 9 * ((M 25 ∪ M 49).card + U.card) ≤ x := by omega
  omega

