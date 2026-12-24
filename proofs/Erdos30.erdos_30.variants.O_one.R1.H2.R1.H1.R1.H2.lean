import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R1_H2_R1_H1_R1

/-!
# Exact weighted difference count for Sidon sets

Credit: @ihor-sokoliuk

Each used difference d with 0 < d < w contributes twice the width w - d.
The complement is taken in range w after reindexing by width.
-/

namespace WindowEnergy

lemma twice_range (w : ℕ) :
    2 * ∑ z ∈ Finset.range w, z + w = w * w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ, mul_add]
    linarith

-- Adapted from erdos_turan_nat in
-- https://github.com/lefttosolve2/open-math-agents/blob/2c0cd9382f4b43e4d2d51d8d69c019229f2345d8/reductions/Erdos30.erdos_30.variants.O_one.R1.H2.R1.lean
-- Credit: @Lexovian
lemma widths (w : ℕ) (A : Finset ℕ) (hSid : IsSidon (A : Set ℕ)) :
    let P := (A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.2 - p.1 < w
    let g : ℕ × ℕ → ℕ := fun p ↦ w - (p.2 - p.1)
    (∑ z ∈ Finset.range w \ P.image g, z) +
      (∑ p ∈ P, g p) = ∑ z ∈ Finset.range w, z := by
  intro P g
  have hinj : Set.InjOn g (P : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
    obtain ⟨⟨hp1, hp2⟩, hplt, hpdiff⟩ := hp
    obtain ⟨⟨hq1, hq2⟩, hqlt, hqdiff⟩ := hq
    have hsum_eq : p.2 + q.1 = q.2 + p.1 := by dsimp [g] at heq; omega
    rcases hSid p.2 hp2 q.2 hq2 q.1 hq1 p.1 hp1 hsum_eq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h2.symm h1
    · omega
  have hsub : P.image g ⊆ Finset.range w := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_range]
    dsimp [g]
    omega
  rw [← Finset.sum_image (f := fun z : ℕ ↦ z) hinj]
  exact Finset.sum_sdiff hsub

end WindowEnergy

-- Adapted from erdos_turan_nat in
-- https://github.com/lefttosolve2/open-math-agents/blob/2c0cd9382f4b43e4d2d51d8d69c019229f2345d8/reductions/Erdos30.erdos_30.variants.O_one.R1.H2.R1.lean
-- Credit: @Lexovian
theorem OMA.solution : OMA.R_Erdos30_erdos_30_variants_O_one_R1_H2_R1_H1_R1.H2 := by
  intro L w A hA hSid
  let J : Finset ℕ := Finset.Icc 1 (L + w)
  let win (x j : ℕ) : Prop := j < x + w ∧ x ≤ j
  let cnt (j : ℕ) : ℕ := (A.filter (fun x ↦ win x j)).card
  have hsum1 : ∑ j ∈ J, cnt j = w * A.card := by
    calc
      ∑ j ∈ J, cnt j
          = ∑ j ∈ J, ∑ x ∈ A, (if win x j then 1 else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [cnt]
            rw [Finset.card_filter]
      _ = ∑ x ∈ A, ∑ j ∈ J, (if win x j then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ A, w := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxI := Finset.mem_Icc.mp (hA hx)
            rw [← Finset.card_filter]
            have hfilt : J.filter (fun j ↦ win x j) = Finset.Ico x (x + w) := by
              ext j
              simp only [J, win, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
              omega
            rw [hfilt, Nat.card_Ico]
            omega
      _ = w * A.card := by simp [mul_comm]
  refine ⟨hsum1, ?_⟩
  have hpair_card (p : ℕ × ℕ) (hp : p ∈ A ×ˢ A) :
      (J.filter (fun j ↦ win p.1 j ∧ win p.2 j)).card =
        (if p.1 = p.2 then w else 0) +
        (if p.1 < p.2 ∧ p.2 - p.1 < w then w - (p.2 - p.1) else 0) +
        (if p.2 < p.1 ∧ p.1 - p.2 < w then w - (p.1 - p.2) else 0) := by
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hxI := Finset.mem_Icc.mp (hA hp1)
    have hyI := Finset.mem_Icc.mp (hA hp2)
    have hf : J.filter (fun j ↦ win p.1 j ∧ win p.2 j) =
        Finset.Ico (max p.1 p.2) (min p.1 p.2 + w) := by
      ext j
      simp only [J, win, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hf, Nat.card_Ico]
    split_ifs <;> omega
  have hdiag_sum : ∑ p ∈ A ×ˢ A, (if p.1 = p.2 then w else 0) = w * A.card := by
    rw [Finset.sum_product]
    have hinner (x : ℕ) (hx : x ∈ A) : ∑ y ∈ A, (if x = y then w else 0) = w := by
      simp [hx]
    rw [Finset.sum_congr rfl hinner]
    simp [mul_comm]
  have hcnt_sq (j : ℕ) : cnt j ^ 2 =
      ∑ p ∈ A ×ˢ A, (if win p.1 j ∧ win p.2 j then 1 else 0) := by
    have hprod : ((A.filter (fun x ↦ win x j)) ×ˢ (A.filter (fun x ↦ win x j))) =
        (A ×ˢ A).filter (fun p ↦ win p.1 j ∧ win p.2 j) := by
      ext ⟨x, y⟩
      simp [Finset.mem_product, Finset.mem_filter, and_assoc, and_left_comm]
    rw [sq, ← Finset.card_product, hprod, Finset.card_filter]
  have hswap : ∑ j ∈ J, cnt j ^ 2 =
      ∑ p ∈ A ×ˢ A, (J.filter (fun j ↦ win p.1 j ∧ win p.2 j)).card := by
    calc
      ∑ j ∈ J, cnt j ^ 2
          = ∑ j ∈ J, ∑ p ∈ A ×ˢ A, (if win p.1 j ∧ win p.2 j then 1 else 0) :=
            Finset.sum_congr rfl fun j _ ↦ hcnt_sq j
      _ = ∑ p ∈ A ×ˢ A, ∑ j ∈ J, (if win p.1 j ∧ win p.2 j then 1 else 0) :=
            Finset.sum_comm
      _ = ∑ p ∈ A ×ˢ A, (J.filter (fun j ↦ win p.1 j ∧ win p.2 j)).card := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.card_filter]
  have hs := Finset.sum_congr rfl hpair_card
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hdiag_sum] at hs
  let f (x y : ℕ) := if x < y ∧ y - x < w then w - (y - x) else 0
  have hrev : (∑ p ∈ A ×ˢ A, f p.2 p.1) = ∑ p ∈ A ×ˢ A, f p.1 p.2 := by
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm]
  dsimp only [f] at hrev
  rw [hrev, ← Finset.sum_filter (s := A ×ˢ A)
    (p := fun p ↦ p.1 < p.2 ∧ p.2 - p.1 < w)] at hs
  have hd := WindowEnergy.widths w A hSid
  change (∑ j ∈ J, cnt j ^ 2) + 2 *
    (∑ z ∈ Finset.range w \ ((A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ p.2 - p.1 < w).image
      (fun p ↦ w - (p.2 - p.1)), z) + w = w * (A.card + w)
  rw [hswap, hs, mul_add w A.card]
  dsimp only at hd
  linarith only [hd, WindowEnergy.twice_range w]

