import OMAReductions.R_Erdos1109_erdos_1109_R1_H2_R1_H2_R2

-- Credit: @ihor-sokoliuk

/-! # Extending squarefree sumsets to independent local choices -/

open Finset OMA.R_Erdos1109_erdos_1109_R1_H2_R1_H2_R2
open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos1109_erdos_1109_R1_H2_R1_H2_R2.H1 := by
  intro N A hA hs P K D
  let B := K.filter fun q =>
    (∃ x ∈ A, (x : ZMod (q.1 ^ 2)).val = q.2) ∨
    (q ∈ D ∧ ∀ x ∈ A, (-(x : ZMod (q.1 ^ 2))).val ≠ q.2)
  refine ⟨B, filter_subset _ _, ?_, ?_⟩
  · intro x hx
    refine mem_filter.mpr ⟨hA hx, ?_⟩
    intro p hp
    have hprime := (mem_filter.mp hp).2
    have hsq : p ^ 2 ≤ 2 * N := Nat.le_sqrt'.mp (mem_Icc.mp (mem_filter.mp hp).1).2
    let _ : NeZero (p ^ 2) := ⟨pow_ne_zero _ hprime.ne_zero⟩
    let r := (x : ZMod (p ^ 2))
    have avoid : ∀ y ∈ A, (y : ZMod (p ^ 2)) ≠ -r := by
      intro y hy h
      have hyx := hs (y + x) (mem_add.mpr ⟨y, hy, x, hx, rfl⟩)
      exact Nat.squarefree_iff_prime_squarefree.mp hyx p hprime ((opposite_iff y x p).mp h)
    have hne : r.val ≠ (-r).val := fun h => avoid x hx (ZMod.val_injective _ h)
    rcases lt_or_gt_of_ne hne with h | h
    · have hn : r ≠ 0 := by
        intro he
        simp [he] at h
      have hpos : 1 ≤ r.val := Nat.pos_of_ne_zero (fun hz => hn ((ZMod.val_eq_zero r).mp hz))
      have ht := h
      rw [ZMod.neg_val, if_neg hn] at ht
      have hk : (p, r.val) ∈ K :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hp, mem_Icc.mpr ⟨hpos, by omega⟩⟩, by dsimp; omega⟩
      exact Or.inl ⟨h, mem_filter.mpr ⟨hk, Or.inl ⟨x, hx, rfl⟩⟩⟩
    · refine Or.inr ⟨h, ?_⟩
      intro hb
      rcases (mem_filter.mp hb).2 with ⟨y, hy, he⟩ | ⟨_, hnot⟩
      · exact avoid y hy (ZMod.val_injective (p ^ 2) he)
      · exact hnot x hx rfl
  · intro q hq hu
    constructor
    · intro hb
      rcases (mem_filter.mp hb).2 with ⟨y, hy, he⟩ | ⟨hd, _⟩
      · exact ((hu y hy).1 he).elim
      · exact hd
    · intro hd
      exact mem_filter.mpr ⟨hq, Or.inr ⟨hd, fun x hx => (hu x hx).2⟩⟩
