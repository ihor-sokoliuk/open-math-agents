import OMAReductions.R_Erdos30_erdos_30_R1_H2_R2_H1_R2

/-!
# Excess of a set of positive integers

Match the number of missing entries in [1,M] with the number above M.
If there are h of each, the h distinct positive outside distances
cost at least h(h+1)/2. The h distinct nonnegative inside distances
cost at least h(h−1)/2. The total cost is at least h².
-/
-- Credit: @ihor-sokoliuk

open Finset OMA.R_Erdos30_erdos_30_R1_H2_R2_H1_R2

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R1_H2_R2_H1_R2.H2 := by
  have identity (S : Finset ℕ) (hS : 0 ∉ S) :
      let n := S.card
      let T := Icc 1 n
      2 * (∑ x ∈ S, x) = n * (n + 1) +
        2 * ((∑ x ∈ S \ T, (x - n)) + ∑ x ∈ T \ S, (n - x)) := by
    intro n T
    have ht : T.card = n := by simp [T]
    have hc : (S \ T).card = (T \ S).card := card_sdiff_comm ht.symm
    have hu : (∑ x ∈ S \ T, x) + (∑ x ∈ T, x) =
        (∑ x ∈ T \ S, x) + ∑ x ∈ S, x := by
      rw [← sum_union sdiff_disjoint, ← sum_union sdiff_disjoint,
        sdiff_union_self_eq_union, sdiff_union_self_eq_union, union_comm]
    have h1 : (∑ x ∈ S \ T, (x - n)) + (S \ T).card * n = ∑ x ∈ S \ T, x := by
      rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      refine sum_congr rfl fun x hx => Nat.sub_add_cancel ?_
      obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
      have hn : x ≠ 0 := by rintro rfl; contradiction
      simp only [T, mem_Icc] at hx'
      omega
    have h2 : (∑ x ∈ T \ S, (n - x)) + (∑ x ∈ T \ S, x) = (T \ S).card * n := by
      rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_Icc.mp (mem_sdiff.mp hx).1).2
    have ht' : 2 * (∑ x ∈ T, x) = n * (n + 1) := triangular n
    rw [hc] at h1
    omega
  have lower (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ S, 0 < f x)
      (hi : Set.InjOn f S) : S.card * (S.card + 1) ≤ 2 * ∑ x ∈ S, f x := by
    have hn : 0 ∉ S.image f := by
      intro h
      obtain ⟨x, hx, he⟩ := mem_image.mp h
      exact (hf x hx).ne' he
    have h := identity _ hn
    dsimp only at h
    rw [sum_image hi, card_image_of_injOn hi] at h
    omega
  intro D hD M T E
  refine ⟨identity D hD, ?_⟩
  have hi (x : ℕ) (hx : x ∈ D \ T) : M < x := by
    obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
    have hn : x ≠ 0 := by rintro rfl; contradiction
    simp only [T, mem_Icc] at hx'
    omega
  have lo (x : ℕ) (hx : x ∈ T \ D) : x ≤ M := (mem_Icc.mp (mem_sdiff.mp hx).1).2
  have h1 := lower (D \ T) (fun x => x - M) (fun x hx => Nat.sub_pos_of_lt (hi x hx)) (by
    intro x hx y hy h
    have := hi x hx
    have := hi y hy
    change x - M = y - M at h
    omega)
  have h2 := lower (T \ D) (fun x => M - x + 1) (fun _ _ => Nat.succ_pos _) (by
    intro x hx y hy h
    have := lo x hx
    have := lo y hy
    change M - x + 1 = M - y + 1 at h
    omega)
  have hc : (D \ T).card = (T \ D).card :=
    card_sdiff_comm (show D.card = T.card by simp [T, M])
  rw [hc] at h1
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h2
  dsimp only [E]
  nlinarith only [h1, h2]

