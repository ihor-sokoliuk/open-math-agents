import OMAReductions.R_wpc_log_rank_conjecture_R6

/-!
# One-sided covers from low average cross error on residual cells

H1 asks for a large approximately compatible subset of any selected true cells.
A pair of selected cells contributes an error if the row of the first and the
column of the second meet in a false entry. H2 gives a small row test by rank.

After discarding high-error rows, testing at most rank + 1 of the remaining
rows suffices to extract an exact rectangle. A greedy cover only needs to
see one representative of each pair of distinct row and column profiles.
-/

namespace OMA.R_wpc_log_rank_conjecture_R6_H1_R1

open OMA.S_wpc_log_rank_conjecture Finset

/-- A local cross-error estimate. The true cells E may have arbitrary shape. -/
def H1 : Prop :=
  ∃ (k : ℕ) (C : ℝ) (B : ℕ → ℕ), 1 ≤ k ∧
    (∀ r : ℕ, 0 < B r ∧ (B r : ℝ) ≤ (2 : ℝ) ^ (C * Real.logb 2 r ^ k + C)) ∧
    ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (f : X → Y → Bool) (E : Finset (X × Y)), (∀ u ∈ E, f u.1 u.2 = true) →
      ∃ T ⊆ E, E.card ≤ B (commMatrix f).rank * T.card ∧
        16 * ((commMatrix f).rank + 1) *
          (∑ u ∈ T, (T.filter fun v => f u.1 v.2 = false).card) ≤ T.card ^ 2

/-- A small test set distinguishing column restrictions, including the constant true column. -/
def H2 : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (S : Finset X),
    ∃ I ⊆ S, I.card ≤ (commMatrix f).rank + 1 ∧
      (∀ y z : Y, (∀ x ∈ I, f x y = f x z) → ∀ x ∈ S, f x y = f x z) ∧
      (∀ y : Y, (∀ x ∈ I, f x y = true) → ∀ x ∈ S, f x y = true)

section Greedy

variable {α β : Type} [DecidableEq α] [DecidableEq β] {U : Finset α}
  {b : ℕ} {ok : β → Prop} {cells : β → Finset α}

/-- After n steps the final residual size times n is bounded by b times the number
of covered cells. This gives halving at n = b without logarithms. -/
theorem round_bound
    (hit : ∀ E ⊆ U, ∃ w, ok w ∧ E.card ≤ b * (E ∩ cells w).card)
    (n : ℕ) (E : Finset α) (he : E ⊆ U) :
    ∃ (W : Finset β) (R : Finset α), R ⊆ E ∧ (∀ w ∈ W, ok w) ∧
      (∀ u ∈ E, u ∈ R ∨ ∃ w ∈ W, u ∈ cells w) ∧ W.card ≤ n ∧
      n * R.card + b * R.card ≤ b * E.card := by
  induction n generalizing E with
  | zero => exact ⟨∅, E, Subset.rfl, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hhit⟩ := hit E he
    obtain ⟨W, R, hr, hok, hcov, hwc, hbound⟩ :=
      ih (E \ cells w) (sdiff_subset.trans he)
    refine ⟨insert w W, R, hr.trans sdiff_subset, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact hw
      · exact hok a ha
    · intro u hu
      by_cases hh : u ∈ cells w
      · exact Or.inr ⟨w, mem_insert_self _ _, hh⟩
      rcases hcov u (mem_sdiff.mpr ⟨hu, hh⟩) with h | ⟨a, ha, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, mem_insert_of_mem ha, h⟩
    · exact (card_insert_le _ _).trans (Nat.succ_le_succ hwc)
    · have hle := card_le_card (hr.trans sdiff_subset)
      have hpart := congrArg (fun x : ℕ => b*x) (card_sdiff_add_card_inter E (cells w))
      simp only [Nat.mul_add] at hpart
      rw [Nat.succ_mul]
      omega

theorem greedy (hb : 0 < b)
    (hit : ∀ E ⊆ U, ∃ w, ok w ∧ E.card ≤ b * (E ∩ cells w).card)
    (d : ℕ) (E : Finset α) (he : E ⊆ U) (hsize : E.card < 2 ^ d) :
    ∃ W : Finset β, (∀ w ∈ W, ok w) ∧ (∀ u ∈ E, ∃ w ∈ W, u ∈ cells w) ∧
      W.card ≤ d * b := by
  induction d generalizing E with
  | zero =>
    have : E = ∅ := card_eq_zero.mp (by simpa using hsize)
    subst E
    exact ⟨∅, by simp⟩
  | succ d ih =>
    obtain ⟨W, R, hr, hok, hcov, hwc, hbound⟩ := round_bound hit b E he
    rw [← Nat.mul_add] at hbound
    have hle := Nat.le_of_mul_le_mul_left hbound hb
    rw [pow_succ] at hsize
    obtain ⟨V, hv, hc, hvc⟩ := ih R (hr.trans he) (by omega)
    refine ⟨V ∪ W, ?_, ?_, ?_⟩
    · intro a ha
      exact (mem_union.mp ha).elim (hv a) (hok a)
    · intro u hu
      rcases hcov u hu with h | ⟨a, ha, h⟩
      · obtain ⟨a, ha, h⟩ := hc u h
        exact ⟨a, mem_union_left _ ha, h⟩
      · exact ⟨a, mem_union_right _ ha, h⟩
    · rw [Nat.succ_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add hvc hwc)

end Greedy

section Matrices

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Low average cross error gives a rectangle hitting half the selected cells.
The count is in cells, so rows and columns are weighted by their multiplicity in T. -/
theorem clean (tests : H2) (f : X → Y → Bool) (T : Finset (X × Y))
    (herr : 16 * ((commMatrix f).rank + 1) *
      (∑ u ∈ T, (T.filter fun v => f u.1 v.2 = false).card) ≤ T.card ^ 2) :
    ∃ (A : Finset X) (B : Finset Y), (∀ x ∈ A, ∀ y ∈ B, f x y = true) ∧
      T.card ≤ 2 * (T ∩ (A ×ˢ B)).card := by
  classical
  let r := (commMatrix f).rank + 1
  let bad := fun x : X => T.filter fun v => f x v.2 = false
  let A := univ.filter fun x => 4 * r * (bad x).card ≤ T.card
  let P := T.filter fun u => u.1 ∉ A
  have hp : 4 * P.card ≤ T.card := by
    by_cases ht : T.card = 0
    · have := card_le_card (show P ⊆ T from filter_subset _ _)
      omega
    have hsum : P.card * T.card ≤ 4 * r * (∑ u ∈ T, (bad u.1).card) := by
      calc
        _ = ∑ _u ∈ P, T.card := by simp
        _ ≤ ∑ u ∈ P, 4 * r * (bad u.1).card := by
          apply sum_le_sum
          intro u hu
          have hn := (mem_filter.mp hu).2
          exact le_of_not_ge (fun h => hn (mem_filter.mpr ⟨mem_univ _, h⟩))
        _ ≤ ∑ u ∈ T, 4 * r * (bad u.1).card :=
          sum_le_sum_of_subset (filter_subset _ _)
        _ = _ := by rw [mul_sum]
    change 16 * r * (∑ u ∈ T, (bad u.1).card) ≤ T.card ^ 2 at herr
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero ht)
    nlinarith only [hsum, herr]
  obtain ⟨I, hi, hsize, _, hon⟩ := tests X Y f A
  let Q := I.biUnion bad
  have hq : 4 * Q.card ≤ T.card := by
    have hsum : 4 * r * Q.card ≤ r * T.card := by
      calc
        _ ≤ 4 * r * (∑ x ∈ I, (bad x).card) := Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ x ∈ I, 4 * r * (bad x).card := mul_sum _ _ _
        _ ≤ ∑ _x ∈ I, T.card := sum_le_sum (fun x hx => (mem_filter.mp (hi hx)).2)
        _ = I.card * T.card := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hsize
    apply Nat.le_of_mul_le_mul_left _ (show 0 < r by unfold r; omega)
    nlinarith only [hsum]
  let B := univ.filter fun y => ∀ x ∈ I, f x y = true
  refine ⟨A, B, fun x hx y hy => hon y (mem_filter.mp hy).2 x hx, ?_⟩
  have sub : T ⊆ (T ∩ (A ×ˢ B)) ∪ (P ∪ Q) := by
    intro u hu
    by_cases h : u ∈ P ∪ Q
    · exact mem_union_right _ h
    have hA : u.1 ∈ A := by
      by_contra hn
      exact h (mem_union_left _ (mem_filter.mpr ⟨hu, hn⟩))
    have hB : u.2 ∈ B := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro x hx
      cases hf : f x u.2
      · exact False.elim (h (mem_union_right _ (mem_biUnion.mpr
          ⟨x, hx, mem_filter.mpr ⟨hu, hf⟩⟩)))
      · rfl
    exact mem_union_left _ (mem_inter.mpr ⟨hu, mem_product.mpr ⟨hA, hB⟩⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le P Q
  omega

/-- The product of two bit strings of length at most rank + 1 distinguishes all
pairs of row and column profiles. Keep one true cell from each occupied class. -/
theorem compress (tests : H2) (f : X → Y → Bool) :
    ∃ U : Finset (X × Y), U.card ≤ 2 ^ (2 * ((commMatrix f).rank + 1)) ∧
      (∀ u ∈ U, f u.1 u.2 = true) ∧
      ∀ x y, f x y = true → ∃ u ∈ U, f x = f u.1 ∧ (∀ a, f a y = f a u.2) := by
  classical
  obtain ⟨I, _, hi, ei, _⟩ := tests X Y f univ
  obtain ⟨J, _, hj, ej, _⟩ := tests Y X (fun y x => f x y) univ
  have ht : commMatrix (fun y x => f x y) = (commMatrix f).transpose := rfl
  rw [ht, Matrix.rank_transpose] at hj
  let key : X × Y → (↥J → Bool) × (↥I → Bool) :=
    fun u => (fun y => f u.1 y, fun x => f x u.2)
  let E := univ.filter (fun u : X × Y => f u.1 u.2 = true)
  have hsur : Set.SurjOn key E (E.image key) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    exact ⟨u, hu, rfl⟩
  obtain ⟨U, hsub, hinj, himg⟩ := exists_subset_injOn_image_eq_of_surjOn (f:=key) (↑E : Set (X × Y)) (E.image key) hsur
  refine ⟨U, ?_, fun u hu => (mem_filter.mp (hsub hu)).2, ?_⟩
  · have hc := card_le_univ (U.image key)
    rw [card_image_of_injOn hinj] at hc
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      ← pow_add] at hc
    exact hc.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · intro x y hf
    have hm : key (x,y) ∈ U.image key := by
      rw [himg]
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hf⟩)
    obtain ⟨u, hu, hkey⟩ := mem_image.mp hm
    refine ⟨u, hu, ?_, ?_⟩
    · funext y'
      exact ej x u.1 (fun b hb => congrFun (congrArg Prod.fst hkey.symm) ⟨b,hb⟩) y' (mem_univ _)
    · exact fun a => ei y u.2 (fun b hb => congrFun (congrArg Prod.snd hkey.symm) ⟨b,hb⟩)
        a (mem_univ _)

/-- Pass a cover of representatives back to all true inputs by saturating the two sides. -/
theorem lift_cover (f : X → Y → Bool) (U : Finset (X × Y))
    (hu : ∀ x y, f x y = true → ∃ u ∈ U, f x = f u.1 ∧ (∀ a, f a y = f a u.2))
    (W : Finset (Finset X × Finset Y))
    (hok : ∀ w ∈ W, ∀ x ∈ w.1, ∀ y ∈ w.2, f x y = true)
    (hcov : ∀ u ∈ U, ∃ w ∈ W, u ∈ w.1 ×ˢ w.2) :
    ∃ V : Finset (Finset X × Finset Y),
      (∀ w ∈ V, ∀ x ∈ w.1, ∀ y ∈ w.2, f x y = true) ∧
      (∀ x y, f x y = true → ∃ w ∈ V, x ∈ w.1 ∧ y ∈ w.2) ∧ V.card ≤ W.card := by
  classical
  let grow : Finset X × Finset Y → Finset X × Finset Y := fun w =>
    (univ.filter (fun x => ∃ a ∈ w.1, f x = f a),
     univ.filter (fun y => ∃ b ∈ w.2, ∀ a, f a y = f a b))
  refine ⟨W.image grow, ?_, ?_, card_image_le⟩
  · intro v hv x hx y hy
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    obtain ⟨a, ha, ea⟩ := (mem_filter.mp hx).2
    obtain ⟨b, hb, eb⟩ := (mem_filter.mp hy).2
    rw [ea, eb a]
    exact hok w hw a ha b hb
  · intro x y h
    obtain ⟨u, hu, hrow, hcol⟩ := hu x y h
    obtain ⟨w, hw, hm⟩ := hcov u hu
    obtain ⟨ha, hb⟩ := mem_product.mp hm
    exact ⟨grow w, mem_image_of_mem _ hw, mem_filter.mpr ⟨mem_univ _, u.1, ha, hrow⟩,
      mem_filter.mpr ⟨mem_univ _, u.2, hb, hcol⟩⟩

end Matrices

theorem absorb_factor {k r b : ℕ} {C : ℝ} (hk : 1 ≤ k)
    (hb : (b : ℝ) ≤ (2 : ℝ) ^ (C * Real.logb 2 r ^ k + C)) :
    (((2 * (r + 1) + 1) * (2 * b) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((C+5) * Real.logb 2 r ^ k + (C+5)) := by
  let L := Real.logb 2 (r : ℝ)
  have hl : 0 ≤ L := OMA.R_wpc_log_rank_conjecture_R6.logb_rank_nonneg _
  have hpow : 0 ≤ L ^ k := pow_nonneg hl _
  have hle : L ≤ L ^ k + 1 := by
    rcases le_total L 1 with h | h
    · linarith
    · linarith [le_self_pow₀ h (show k ≠ 0 by omega)]
  have hconst : (2 * ((r : ℝ) + 1) + 1) * 2 ≤ (2 : ℝ) ^ (4 + L) := by
    rw [Real.rpow_add (by norm_num)]
    rcases Nat.eq_zero_or_pos r with h | h
    · subst r
      norm_num [L]
    · have hr : 1 ≤ (r : ℝ) := by exact_mod_cast h
      unfold L
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
      norm_num
      linarith
  push_cast
  rw [← mul_assoc]
  refine (mul_le_mul hconst hb (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  change 4 + L + (C * L ^ k + C) ≤ (C+5) * L ^ k + (C+5)
  linarith

theorem main : H1 → H2 → OMA.R_wpc_log_rank_conjecture_R6.H1 := by
  rintro ⟨k, C, B, hk, hb, approx⟩ tests
  refine ⟨k, C+5, ?_⟩
  intro X Y _ _ _ _ f
  obtain ⟨U, hsize, htrue, hu⟩ := compress tests f
  let r := (commMatrix f).rank
  let ok := fun w : Finset X × Finset Y => ∀ x ∈ w.1, ∀ y ∈ w.2, f x y = true
  let cells := fun w : Finset X × Finset Y => w.1 ×ˢ w.2
  have hit : ∀ E ⊆ U, ∃ w, ok w ∧ E.card ≤ 2 * B r * (E ∩ cells w).card := by
    intro E he
    obtain ⟨T, ht, hmass, herr⟩ := approx X Y f E (fun u h => htrue u (he h))
    obtain ⟨A, D, hone, hc⟩ := clean tests f T herr
    refine ⟨(A,D), hone, hmass.trans ?_⟩
    have hsub : T ∩ (A ×ˢ D) ⊆ E ∩ (A ×ˢ D) := inter_subset_inter ht Subset.rfl
    have hle := hc.trans (Nat.mul_le_mul_left _ (card_le_card hsub))
    rw [Nat.mul_comm 2 (B r), Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hle
  have hlt : U.card < 2 ^ (2*(r+1)+1) :=
    lt_of_le_of_lt hsize (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  obtain ⟨W, hok, hcov, hw⟩ := greedy (Nat.mul_pos (by decide) (hb r).1) hit _ U Subset.rfl hlt
  obtain ⟨V, hv, hfull, hcard⟩ := lift_cover f U hu W hok hcov
  exact ⟨V, hv, hfull, (Nat.cast_le.mpr (hcard.trans hw)).trans (absorb_factor hk (hb r).2)⟩

end OMA.R_wpc_log_rank_conjecture_R6_H1_R1

