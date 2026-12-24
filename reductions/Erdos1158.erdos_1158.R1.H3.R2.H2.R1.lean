import OMAReductions.R_Erdos1158_erdos_1158_R1_H3_R2

-- Credit: @ihor-sokoliuk

/-!
A last-coordinate deletion criterion for the arrays of
reductions/Erdos1158.erdos_1158.R1.H3.R2.lean.
For each unlabelled base box, charge one deleted entry per common last
coordinate in excess of r−1. The exact charge counts their union, so
it can be smaller when several base boxes choose the same entry.
-/

namespace OMA.R_Erdos1158_erdos_1158_R1_H3_R2_H2_R1

open Filter Finset

/-- Delete a chosen entry from each marked full slice. Overlapping choices
are charged only once, even when different patterns have different marks. -/
def H1 : Prop :=
  ∀ {I X Y : Type} [Fintype I] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (F : I → Y → Finset X) (A : Finset X) (D : I → Finset Y) (pick : I → Y → X),
    (∀ i, D i ⊆ univ.filter (fun y => F i y ⊆ A)) → (∀ i y, pick i y ∈ F i y) →
    let U := univ.biUnion (fun i => (D i).image (pick i))
    U ⊆ A ∧ (A \ U).card + U.card = A.card ∧ U.card ≤ (∑ i, (D i).card) ∧
    ∀ i, (univ.filter (fun y => F i y ⊆ A \ U)).card ≤
      (univ.filter (fun y => F i y ⊆ A)).card - (D i).card

/-- An open net size estimate for unrestricted arrays with t = d+1.
B indexes each choice of r-element subsets of the first d axes once. -/
def H2 : Prop := ∀ d r : ℕ, 3 ≤ d+1 → 2 ≤ r → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  ∃ (q : ℕ) (A : Finset (Fin (d+1) → Fin q)), (d+1) * q ≤ n ∧
    let F := fun (B : Fin d → {s : Finset (Fin q) // s.card = r}) (y : Fin q) =>
      univ.filter fun x : Fin (d+1) → Fin q =>
        x (Fin.last d) = y ∧ ∀ k : Fin d, x k.castSucc ∈ (B k).val
    (n : ℝ) ^ (((d+1 : ℕ) : ℝ) - (r : ℝ) ^ (1 - ((d+1 : ℕ) : ℝ)) - ε) +
      ((∑ B, ((univ.filter (fun y => F B y ⊆ A)).card - (r-1)) : ℕ) : ℝ) ≤ A.card

/-- Cap the number of complete slices at k, paying at most the total excess. -/
theorem prune (del : H1) {I X Y : Type} [Fintype I] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (F : I → Y → Finset X)
    (A : Finset X) (k : ℕ) (hne : ∀ i y, (F i y).Nonempty) :
    ∃ B ⊆ A, (∀ i, (univ.filter (fun y => F i y ⊆ B)).card ≤ k) ∧
      A.card ≤ B.card + ∑ i, ((univ.filter (fun y => F i y ⊆ A)).card - k) := by
  let C := fun i => univ.filter (fun y => F i y ⊆ A)
  have ex (i : I) : ∃ D ⊆ C i, D.card = (C i).card - k :=
    exists_subset_card_eq (Nat.sub_le _ _)
  choose D hD hsize using ex
  have point (i : I) (y : Y) : ∃ x, x ∈ F i y := hne i y
  choose pick hpick using point
  let U := univ.biUnion (fun i => (D i).image (pick i))
  obtain ⟨_, heq, hle, hrem⟩ := del F A D pick hD hpick
  refine ⟨A \ U, sdiff_subset, fun i => (hrem i).trans ?_, ?_⟩
  · change (C i).card - (D i).card ≤ k
    rw [hsize]
    omega
  · rw [← heq]
    exact Nat.add_le_add_left (hle.trans (le_of_eq (sum_congr rfl fun i _ => hsize i))) _

/-- Each base box has a point in every slice. -/
theorem slices_nonempty {d q r : ℕ} (hr : 0 < r) (B : Fin d → {s : Finset (Fin q) // s.card = r}) (y : Fin q) :
    (univ.filter fun x : Fin (d+1) → Fin q =>
      x (Fin.last d) = y ∧ ∀ k : Fin d, x k.castSucc ∈ (B k).val).Nonempty := by
  have hx (k : Fin d) : ∃ x, x ∈ (B k).val :=
    card_pos.mp (by rw [(B k).property]; exact hr)
  choose x h using hx
  refine ⟨Fin.snoc x y, mem_filter.mpr ⟨mem_univ _, ?_, fun k => ?_⟩⟩
  · simp
  · simpa using h k

/-- The embedded-box condition is exactly the cap on the number of common
last coordinates. The reverse direction selects labels independently in
each coordinate, including the last. -/
theorem slice_iff {d q r : ℕ} (hr : 0 < r) (A : Finset (Fin (d+1) → Fin q)) :
    let F := fun (B : Fin d → {s : Finset (Fin q) // s.card = r}) (y : Fin q) =>
      univ.filter fun x : Fin (d+1) → Fin q =>
        x (Fin.last d) = y ∧ ∀ k : Fin d, x k.castSucc ∈ (B k).val
    (∀ b : Fin (d+1) → (Fin r ↪ Fin q),
      ¬ ∀ a : Fin (d+1) → Fin r, (fun k => b k (a k)) ∈ A) ↔
      ∀ B, (univ.filter (fun y => F B y ⊆ A)).card ≤ r-1 := by
  intro F
  constructor
  · intro free B
    let C := univ.filter (fun y => F B y ⊆ A)
    change C.card ≤ r-1
    by_contra! h
    have hc : Fintype.card (Fin r) ≤ Fintype.card C := by
      rw [Fintype.card_fin, Fintype.card_coe]
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    let g : Fin r ↪ Fin q := e.trans (Function.Embedding.subtype _)
    let f (k : Fin d) : Fin r ↪ Fin q :=
      (Finset.equivFinOfCardEq (B k).property).symm.toEmbedding.trans
        (Function.Embedding.subtype _)
    have hf (k : Fin d) (j : Fin r) : f k j ∈ (B k).val :=
      ((Finset.equivFinOfCardEq (B k).property).symm j).property
    let b : Fin (d+1) → (Fin r ↪ Fin q) := Fin.snoc f g
    apply free b
    intro a
    have hg : g (a (Fin.last d)) ∈ C := (e (a (Fin.last d))).property
    apply (mem_filter.mp hg).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, fun k => ?_⟩
    · simp [b]
    · simpa [b] using hf k (a k.castSucc)
  · intro cap b full
    let B : Fin d → {s : Finset (Fin q) // s.card = r} :=
      fun k => ⟨univ.map (b k.castSucc), by simp⟩
    let C := univ.filter (fun y => F B y ⊆ A)
    have sub : univ.map (b (Fin.last d)) ⊆ C := by
      intro y hy
      obtain ⟨j, _, rfl⟩ := mem_map.mp hy
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      intro x hx
      obtain ⟨_, hlast, hbase⟩ := mem_filter.mp hx
      have ex (k : Fin d) : ∃ i, b k.castSucc i = x k.castSucc := by
        obtain ⟨i, _, hi⟩ := mem_map.mp (hbase k)
        exact ⟨i, hi⟩
      choose a ha using ex
      have he : (fun k => b k ((Fin.snoc a j : Fin (d+1) → Fin r) k)) = x := by
        funext k
        refine Fin.lastCases ?_ (fun l => ?_) k
        · simpa using hlast.symm
        · simpa using ha l
      exact he ▸ full (Fin.snoc a j)
    have hle := (card_le_card sub).trans (cap B)
    simp only [card_map, card_univ, Fintype.card_fin] at hle
    omega

/-- At every fixed size and every real target, the net size condition and
the box-free condition are equivalent. No asymptotic slack is used. -/
theorem net_iff (del : H1) {d q r : ℕ} (hr : 0 < r) (m : ℝ) :
    let F := fun (B : Fin d → {s : Finset (Fin q) // s.card = r}) (y : Fin q) =>
      univ.filter fun x : Fin (d+1) → Fin q =>
        x (Fin.last d) = y ∧ ∀ k : Fin d, x k.castSucc ∈ (B k).val
    (∃ A : Finset (Fin (d+1) → Fin q), m +
      ((∑ B, ((univ.filter (fun y => F B y ⊆ A)).card - (r-1)) : ℕ) : ℝ) ≤ A.card) ↔
    ∃ A : Finset (Fin (d+1) → Fin q),
      (∀ b : Fin (d+1) → (Fin r ↪ Fin q),
        ¬ ∀ a : Fin (d+1) → Fin r, (fun k => b k (a k)) ∈ A) ∧ m ≤ A.card := by
  intro F
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨T, _, hcap, hsize⟩ := prune del F A (r-1) (slices_nonempty hr)
    refine ⟨T, (slice_iff hr T).mpr hcap, ?_⟩
    let cost := ∑ B, ((univ.filter (fun y => F B y ⊆ A)).card - (r-1))
    have hle : (A.card : ℝ) ≤ (T.card : ℝ) + (cost : ℝ) := by exact_mod_cast hsize
    exact (add_le_add_iff_right (cost : ℝ)).mp (hA.trans hle)
  · rintro ⟨A, hfree, hA⟩
    have cap := (slice_iff hr A).mp hfree
    have zero : (∑ B, ((univ.filter (fun y => F B y ⊆ A)).card - (r-1))) = 0 :=
      sum_eq_zero fun B _ => Nat.sub_eq_zero_of_le (cap B)
    refine ⟨A, ?_⟩
    rw [zero, Nat.cast_zero, add_zero]
    exact hA

theorem equivalent (del : H1) : H2 ↔ OMA.R_Erdos1158_erdos_1158_R1_H3_R2.H2 := by
  constructor
  · intro h t r ht hr ε hε
    cases t with
    | zero => omega
    | succ d =>
      filter_upwards [h d r ht hr ε hε] with n hn
      obtain ⟨q, A, hq, hA⟩ := hn
      obtain ⟨T, ht', hcount⟩ := (net_iff del (d := d) (q := q) (r := r) (by omega)
        ((n : ℝ) ^ (((d+1 : ℕ) : ℝ) - (r : ℝ) ^ (1 - ((d+1 : ℕ) : ℝ)) - ε))).mp ⟨A, hA⟩
      exact ⟨q, T, hq, ht', hcount⟩
  · intro h d r hd hr ε hε
    filter_upwards [h (d+1) r hd hr ε hε] with n hn
    obtain ⟨q, A, hq, hf, hsize⟩ := hn
    obtain ⟨T, ht⟩ := (net_iff del (d := d) (q := q) (r := r) (by omega)
      ((n : ℝ) ^ (((d+1 : ℕ) : ℝ) - (r : ℝ) ^ (1 - ((d+1 : ℕ) : ℝ)) - ε))).mpr ⟨A, hf, hsize⟩
    exact ⟨q, T, hq, ht⟩

theorem main : H1 → H2 → OMA.R_Erdos1158_erdos_1158_R1_H3_R2.H2 :=
  fun del => (equivalent del).mp

end OMA.R_Erdos1158_erdos_1158_R1_H3_R2_H2_R1
