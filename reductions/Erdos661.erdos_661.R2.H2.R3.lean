import OMAReductions.R_Erdos661_erdos_661_R2
import Mathlib

/-!
# A scalar completion criterion for squared cross distances

Credit: @ihor-sokoliuk
The dyadic target is from @Oceanswave in reductions/Erdos661.erdos_661.R2.lean.
The earlier Erdos661StepH2.gram by @ivillar in proofs/Erdos661.erdos_661.R1.H2.lean used positive
semidefiniteness and a rank bound. Here the witnesses satisfy only explicit scalar
identities and inequalities. The anchor and both pivots lie in the first color.
-/

open Filter Finset EuclideanGeometry
open scoped Classical

namespace OMA.R_Erdos661_erdos_661_R2_H2_R3

/-- The open input is a real table with a small finite palette on the cross block.
All pivot inequalities are strict. The residual table R has rank one. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    let I := Fin (2 ^ k)
    let J := I ⊕ I
    ∃ (G : J → J → ℝ) (D : Finset ℝ) (o a b : I),
      (D.card : ℝ) ≤ ε * ((2 ^ k : ℝ) / Real.sqrt (k : ℝ)) ∧
      (∀ i j, G i j = G j i) ∧ (∀ i, G (.inl o) i = 0) ∧
      (∀ i j, i ≠ j → 0 < G i i + G j j - 2 * G i j) ∧
      (∀ i j, G (.inl i) (.inl i) + G (.inr j) (.inr j) - 2 * G (.inl i) (.inr j) ∈ D) ∧
      (let u := (Sum.inl a : J)
       let v := (Sum.inl b : J)
       let R := fun i j => G u u * G i j - G i u * G j u
       0 < G u u ∧ 0 < R v v ∧ ∀ i j, R i j * R v v = R i v * R j v)

/-- Exact realization with a prescribed nonzero first pivot. Includes the case
where all points are parallel to the pivot, with no second pivot. -/
def H2 : Prop :=
  ∀ (ι : Type) (G : ι → ι → ℝ) (a : ι), 0 < G a a →
    let R := fun i j => G a a * G i j - G i a * G j a
    ((∀ i j, R i j = 0) ∨ (∃ b, 0 < R b b ∧ ∀ i j, R i j * R b b = R i b * R j b)) ↔
      ∃ x : ι → ℝ², ∀ i j, G i j = x i 0 * x j 0 + x i 1 * x j 1

lemma distance_sq (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- If all points lie on the line through 0 and u, a fixed distance to y
has at most two possible signs of the projected displacement. -/
lemma off_line {n : ℕ} (D : Finset ℝ) (x : Fin n → ℝ²) (u y : ℝ²)
    (hx : Function.Injective x) (hu : 0 < u 0 * u 0 + u 1 * u 1)
    (hd : ∀ i, dist (x i) y ^ 2 ∈ D) (hsmall : 2 * D.card < n) :
    ∃ i, u 0 * x i 1 - u 1 * x i 0 ≠ 0 := by
  by_contra! hline
  let A := u 0 * u 0 + u 1 * u 1
  let t := fun p : ℝ² => u 0 * p 0 + u 1 * p 1
  let w := fun p : ℝ² => u 0 * p 1 - u 1 * p 0
  have hidentity (p q : ℝ²) :
      A * dist p q ^ 2 = (t p - t q) ^ 2 + (w p - w q) ^ 2 := by
    rw [distance_sq]
    dsimp [A, t, w]
    ring
  have hz : ∀ i, w (x i) = 0 := hline
  let F : Fin n → (↥D × Bool) := fun i =>
    (⟨dist (x i) y ^ 2, hd i⟩, decide (t y ≤ t (x i)))
  have hinj : Function.Injective F := by
    intro i j hij
    have he : dist (x i) y ^ 2 = dist (x j) y ^ 2 :=
      congrArg (fun z : ↥D × Bool => z.1.val) hij
    have hsign : (t y ≤ t (x i)) ↔ (t y ≤ t (x j)) := by
      simpa [F] using congrArg Prod.snd hij
    have hsq := congrArg (A * ·) he
    rw [hidentity, hidentity, hz, hz, add_left_inj] at hsq
    have ht : t (x i) = t (x j) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · linarith
      · by_cases hi : t y ≤ t (x i)
        · linarith [hsign.mp hi]
        · linarith [mt hsign.mpr hi]
    have hzero := hidentity (x i) (x j)
    rw [ht, hz, hz] at hzero
    have hdist : dist (x i) (x j) ^ 2 = 0 := by
      apply (mul_eq_zero.mp (show A * dist (x i) (x j) ^ 2 = 0 by simpa using hzero)).resolve_left
      exact hu.ne'
    exact hx (dist_eq_zero.mp (sq_eq_zero_iff.mp hdist))
  have hc := Fintype.card_le_of_injective F hinj
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at hc
  omega

/-- Decode a labeled table without dropping any vertices or identifying colors. -/
lemma decode {n : ℕ} (D : Finset ℝ) (x : Fin n ⊕ Fin n → ℝ²)
    (hx : Function.Injective x) (hd : ∀ i j, dist (x (.inl i)) (x (.inr j)) ^ 2 ∈ D) :
    ∃ A B : Finset ℝ², A.card = n ∧ B.card = n ∧ Disjoint A B ∧
      (Erdos661.crossDistanceSet A B).card ≤ D.card := by
  let A := univ.image (fun i => x (.inl i))
  let B := univ.image (fun j => x (.inr j))
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · unfold A
    rw [card_image_of_injective _ (fun _ _ h => Sum.inl.inj (hx h))]
    simp
  · unfold B
    rw [card_image_of_injective _ (fun _ _ h => Sum.inr.inj (hx h))]
    simp
  · apply disjoint_left.mpr
    intro z ha hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, he⟩ := mem_image.mp hb
    cases hx he
  · refine le_trans (card_le_card ?_) (card_image_le (s := D) (f := Real.sqrt))
    intro d hm
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp hm
    obtain ⟨hp, hq⟩ := mem_product.mp hpq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨_, hd i j, Real.sqrt_sq dist_nonneg⟩

theorem of_tables : H1 → H2 → OMA.R_Erdos661_erdos_661_R2.H2 := by
  intro tables realize ε hε
  filter_upwards [tables ε hε] with k hk
  obtain ⟨G, D, o, a, b, hD, _, _, hsep, hcross, ha, hb, hp⟩ := hk
  obtain ⟨x, hx⟩ := (realize _ G (.inl a) ha).mp (Or.inr ⟨.inl b, hb, hp⟩)
  have hdist : ∀ i j, dist (x i) (x j) ^ 2 = G i i + G j j - 2 * G i j := by
    intro i j
    simp only [distance_sq, hx]
    ring
  have hi : Function.Injective x := by
    intro i j he
    by_contra h
    have hpos := hsep i j h
    rw [← hdist, he, dist_self] at hpos
    norm_num at hpos
  obtain ⟨A, B, hA, hB, hd, hle⟩ := decode D x hi (fun i j => by rw [hdist]; exact hcross i j)
  exact ⟨A, B, hA, hB, hd, (Nat.cast_le.mpr hle).trans hD⟩

lemma index_points {n : ℕ} (A B : Finset ℝ²)
    (hA : A.card = n) (hB : B.card = n) (hd : Disjoint A B) :
    ∃ p : Fin n ⊕ Fin n → ℝ², Function.Injective p ∧
      ∀ i j, dist (p (.inl i)) (p (.inr j)) ∈ Erdos661.crossDistanceSet A B := by
  let e : Fin n ≃ ↥A := (Fintype.equivFinOfCardEq (by simpa using hA : Fintype.card ↥A = n)).symm
  let f : Fin n ≃ ↥B := (Fintype.equivFinOfCardEq (by simpa using hB : Fintype.card ↥B = n)).symm
  let p : Fin n ⊕ Fin n → ℝ² := Sum.elim (fun i => (e i).val) (fun j => (f j).val)
  refine ⟨p, ?_, fun i j => mem_image.mpr ⟨((e i).val, (f j).val),
    mem_product.mpr ⟨(e i).property, (f j).property⟩, rfl⟩⟩
  have hne : ∀ i j, (e i).val ≠ (f j).val := by
    intro i j h
    exact disjoint_left.mp hd (e i).property (h.symm ▸ (f j).property)
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (e.injective (Subtype.ext h))
  · exact (hne i j h).elim
  · exact (hne j i h.symm).elim
  · exact congrArg Sum.inr (f.injective (Subtype.ext h))

lemma encode {n : ℕ} (D : Finset ℝ) (p : Fin n ⊕ Fin n → ℝ²)
    (hp : Function.Injective p) (hd : ∀ i j, dist (p (.inl i)) (p (.inr j)) ^ 2 ∈ D)
    (hsmall : 2 * D.card < n) (o a : Fin n) (hoa : o ≠ a) :
    ∃ (G : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℝ) (b : Fin n),
      (∀ i j, G i j = G j i) ∧ (∀ i, G (.inl o) i = 0) ∧
      (∀ i j, i ≠ j → 0 < G i i + G j j - 2 * G i j) ∧
      (∀ i j, G (.inl i) (.inl i) + G (.inr j) (.inr j) - 2 * G (.inl i) (.inr j) ∈ D) ∧
      (let u := (Sum.inl a : Fin n ⊕ Fin n)
       let v := (Sum.inl b : Fin n ⊕ Fin n)
       let R := fun i j => G u u * G i j - G i u * G j u
       0 < G u u ∧ 0 < R v v ∧ ∀ i j, R i j * R v v = R i v * R j v) := by
  let x := fun i => p i - p (.inl o)
  let G := fun i j => x i 0 * x j 0 + x i 1 * x j 1
  have hxo : x (.inl o) = 0 := sub_self _
  have hdist (i j) : dist (x i) (x j) = dist (p i) (p j) := by
    simp [x, dist_eq_norm]
  have hform (i j) : G i i + G j j - 2 * G i j = dist (p i) (p j) ^ 2 := by
    rw [← hdist, distance_sq]
    dsimp [G]
    ring
  have hsep (i j) (hne : i ≠ j) : 0 < G i i + G j j - 2 * G i j := by
    rw [hform]
    exact sq_pos_of_pos (dist_pos.mpr (hp.ne hne))
  let u : Fin n ⊕ Fin n := .inl a
  have hu : 0 < G u u := by
    have hh := hsep (.inl o) u (fun h => hoa (Sum.inl.inj h))
    simpa [G, hxo] using hh
  have hx : Function.Injective (fun i => x (.inl i)) := by
    intro i j hij
    exact Sum.inl.inj (hp (sub_left_inj.mp hij))
  obtain ⟨b, hb⟩ := off_line D _ (x u) (x (.inr o)) hx hu
    (fun i => by rw [hdist]; exact hd i o) hsmall
  let w := fun i => x u 0 * x i 1 - x u 1 * x i 0
  have hres (i j) : G u u * G i j - G i u * G j u = w i * w j := by
    dsimp [G, w]
    ring
  refine ⟨G, b, ?_, ?_, hsep, ?_, hu, ?_, ?_⟩
  · intro i j
    dsimp [G]
    ring
  · intro i
    simp [G, hxo]
  · intro i j
    rw [hform]
    exact hd i j
  · dsimp only
    rw [hres, ← sq]
    exact sq_pos_of_ne_zero hb
  · intro i j
    dsimp only
    rw [hres, hres, hres, hres]
    ring

theorem tables_of_dyadic : OMA.R_Erdos661_erdos_661_R2.H2 → H1 := by
  intro h ε hε
  filter_upwards [h (min ε (1 / 4)) (by positivity), eventually_ge_atTop 1] with k hk hk1
  obtain ⟨A, B, hA, hB, hdis, hc⟩ := hk
  obtain ⟨p, hp, hdist⟩ := index_points A B hA hB hdis
  let D := (Erdos661.crossDistanceSet A B).image (fun t => t ^ 2)
  have hD : (D.card : ℝ) ≤ min ε (1 / 4) * ((2 ^ k : ℝ) / Real.sqrt k) :=
    (Nat.cast_le.mpr card_image_le).trans hc
  have hsmall : 2 * D.card < 2 ^ k := by
    have hroot : 1 ≤ Real.sqrt (k : ℝ) := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ k by exact_mod_cast hk1)
    have hd' : (D.card : ℝ) ≤ 1 / 4 * 2 ^ k :=
      hD.trans (mul_le_mul (min_le_right _ _) (div_le_self (by positivity) hroot)
        (by positivity) (by positivity))
    have hs : (2 : ℝ) * D.card < 2 ^ k := by linarith [show (0 : ℝ) < 2 ^ k by positivity]
    exact_mod_cast hs
  have hn : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk1
  let o : Fin (2 ^ k) := ⟨0, by omega⟩
  let a : Fin (2 ^ k) := ⟨1, hn⟩
  have hoa : o ≠ a := by intro he; have hh := congrArg Fin.val he; simp [o, a] at hh
  obtain ⟨G, b, hdata⟩ := encode D p hp
    (fun i j => mem_image.mpr ⟨_, hdist i j, rfl⟩) hsmall o a hoa
  exact ⟨G, D, o, a, b, hD.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)), hdata⟩

theorem main : H1 → H2 → OMA.R_Erdos661_erdos_661_R2.H2 := of_tables

end OMA.R_Erdos661_erdos_661_R2_H2_R3

