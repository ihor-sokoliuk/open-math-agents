import OMAReductions.R_mo_60011_R1

/-!
# Finite Cayley tree approximations with exceptional vertices

Only finitely many conditions at a time are imposed on the maps of words.
At depth m+n we allow fewer than 2^m exceptional vertices, including any
endpoints one wants to discard to remove collisions or incorrect edges.
The 2^m subtrees rooted at level m have disjoint vertex sets, so one has
no exceptional vertices and yields an exact depth-n tree.

The step set is independent of depth. The final enlargement to a generating
set uses the parent's of_finite_tree.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_mo_60011_R1_H2_R2

open OMA.S_mo_60011
open scoped Pointwise

/-- The error fraction may tend to zero along a subsequence of depths.
The exceptional set and the map may change with the requested accuracy. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G], Group.FG G → ExponentialGrowth G → ¬ IsMulTorsion G →
    ¬ (∃ K : Finset G, ∃ c : ℝ, 1 < c ∧ ∀ F : Finset G, c * (F.card : ℝ) ≤ ((F * K).card : ℝ)) →
    (¬ ∃ a b : G, Function.Injective
        (fun l : List Bool => (l.map (fun t => if t then a else b)).prod)) →
    ∃ K : Finset G, ∀ n : ℕ,
      ∃ (m : ℕ) (B : Finset (List Bool)) (f : List Bool → G),
        B.card < 2^m ∧
        (∀ u v : List Bool, u.length ≤ m+n → v.length ≤ m+n → u ∉ B → v ∉ B → f u = f v → u = v) ∧
        (∀ (b : Bool) (l : List Bool), l.length < m+n → l ∉ B → b :: l ∉ B →
          ∃ s, (s ∈ K ∨ s⁻¹ ∈ K) ∧ f (b :: l) = f l * s)

/-- Compactness with a fixed finite set, without any growth hypotheses. -/
def H2 : Prop := ∀ (G : Type) [Group G] (K : Finset G),
    (∀ n : ℕ, ∃ f : List Bool → G,
      (∀ u v : List Bool, u.length ≤ n → v.length ≤ n → f u = f v → u = v) ∧
      (∀ (b : Bool) (l : List Bool), l.length < n →
        ∃ s, (s ∈ K ∨ s⁻¹ ∈ K) ∧ f (b :: l) = f l * s)) →
    ContainsBinaryTree (K : Set G)

theorem clean_suffix (m : ℕ) (B : Finset (List Bool)) (small : B.card < 2^m) :
    ∃ r : List Bool, r.length = m ∧ ∀ l : List Bool, l ++ r ∉ B := by
  let A := B.image (fun w => w.drop (w.length - m))
  have some_root : ∃ r : List.Vector Bool m, r.val ∉ A := by
    by_contra! cover
    have bound : (Finset.univ : Finset (List.Vector Bool m)).card ≤ A.card := by
      apply Finset.card_le_card_of_injOn (fun r => r.val)
      · intro r _
        exact cover r
      · intro u _ v _ e
        exact Subtype.ext e
    have size : A.card ≤ B.card := Finset.card_image_le
    simp only [Finset.card_univ, card_vector, Fintype.card_bool] at bound
    omega
  obtain ⟨r,hr⟩ := some_root
  refine ⟨r.val,r.property,?_⟩
  intro l hl
  apply hr
  exact Finset.mem_image.mpr ⟨l ++ r.val, hl, by simp [r.property]⟩

theorem extract {G : Type} [Group G] (K : Finset G) (m n : ℕ)
    (B : Finset (List Bool)) (f : List Bool → G) (small : B.card < 2^m)
    (inj : ∀ u v : List Bool, u.length ≤ m+n → v.length ≤ m+n →
      u ∉ B → v ∉ B → f u = f v → u = v)
    (step : ∀ (b : Bool) (l : List Bool), l.length < m+n → l ∉ B → b :: l ∉ B →
      ∃ s, (s ∈ K ∨ s⁻¹ ∈ K) ∧ f (b :: l) = f l * s) :
    ∃ g : List Bool → G,
      (∀ u v : List Bool, u.length ≤ n → v.length ≤ n → g u = g v → u = v) ∧
      (∀ (b : Bool) (l : List Bool), l.length < n →
        ∃ s, (s ∈ K ∨ s⁻¹ ∈ K) ∧ g (b :: l) = g l * s) := by
  obtain ⟨r,hr,clean⟩ := clean_suffix m B small
  refine ⟨fun l => f (l ++ r),?_,?_⟩
  · intro u v hu hv e
    exact List.append_cancel_right (inj _ _ (by rw [List.length_append,hr]; omega)
      (by rw [List.length_append,hr]; omega) (clean u) (clean v) e)
  · intro b l hl
    exact step b (l ++ r) (by rw [List.length_append,hr]; omega) (clean l) (clean (b :: l))

theorem main : H1 → H2 → OMA.R_mo_60011_R1.H2 := by
  intro approx compact G _ _ fg exp nt am free
  obtain ⟨K,h⟩ := approx G fg exp nt am free
  apply OMA.R_mo_60011_R1.of_finite_tree fg K
  apply compact G K
  intro n
  obtain ⟨m,B,f,small,inj,step⟩ := h n
  exact extract K m n B f small inj step

/-- Infinite trees give error-free approximations with no extra levels. -/
theorem necessary (sol : OMA.R_mo_60011_R1.H2) : H1 := by
  intro G _ _ fg exp nt am free
  obtain ⟨K,_,f,inj,step⟩ := sol G fg exp nt am free
  exact ⟨K,fun _ => ⟨0,∅,f,by simp,fun _ _ _ _ _ _ h => inj h,
    fun b l _ _ _ => step b l⟩⟩

end OMA.R_mo_60011_R1_H2_R2

