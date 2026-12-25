import OMAReductions.R_Erdos340_erdos_340_variants_cofinite_sub_R1_H2_R1

-- Credit: @ihor-sokoliuk

/-!
Use the recursive state, the lower bound in greedySidon.go and
Finset.IsSidon.eq_of_tsub from FormalConjecturesForMathlib/Combinatorics/Basic.lean.
No evaluation of particular greedy values is needed.
-/

open Finset

private theorem prefix_eq (n : ℕ) :
    (greedySidon.aux n).1.val = (range (n+1)).image greedySidon := by
  induction n with
  | zero =>
    change ({1} : Finset ℕ) = (range 1).image greedySidon
    rw [range_one, image_singleton]
    rfl
  | succ n ih =>
    rw [range_add_one, image_insert, ← ih]
    change (greedySidon.aux n).1.val ∪ {greedySidon (n+1)} =
      insert (greedySidon (n+1)) (greedySidon.aux n).1.val
    ext x
    simp

private theorem prefix_mem {i n : ℕ} (hi : i ≤ n) :
    greedySidon i ∈ (greedySidon.aux n).1.val := by
  rw [prefix_eq]
  exact mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩

private theorem greedy_strict : StrictMono greedySidon := by
  apply strictMono_nat_of_lt_succ
  intro n
  let S := (greedySidon.aux n).1
  have hin : greedySidon n ∈ S.val := prefix_mem (le_refl n)
  have hne : S.val.Nonempty := ⟨_, hin⟩
  let bound := if h : S.val.Nonempty then S.val.max' h + 1 else greedySidon n
  have hnext : bound ≤ greedySidon (n+1) := (greedySidon.go S.val S.property bound).property.1
  dsimp only [bound] at hnext
  rw [dif_pos hne] at hnext
  exact lt_of_lt_of_le (Nat.lt_succ_of_le (le_max' _ _ hin)) hnext

theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants_cofinite_sub_R1_H2_R1.H1 := by
  refine ⟨greedy_strict, ?_⟩
  rintro ⟨i,j⟩ (hij : i < j) ⟨a,b⟩ (hab : a < b) he
  have hs := (greedySidon.aux (max j b)).1.property
  have hj : j ≤ max j b := le_max_left _ _
  have hb : b ≤ max j b := le_max_right _ _
  obtain ⟨hj', hi'⟩ := Finset.IsSidon.eq_of_tsub hs
    (prefix_mem hj) (prefix_mem (hij.le.trans hj))
    (prefix_mem hb) (prefix_mem (hab.le.trans hb))
    (greedy_strict hij) (greedy_strict hab) he
  exact Prod.ext (greedy_strict.injective hi') (greedy_strict.injective hj')
