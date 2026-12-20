import OMAReductions.R_wp_orchard_planting_problem_R2

/-!
Credit: @ihor-sokoliuk. Encode a point set by successive positive widths
and the corresponding signed slopes. A pair of prefix positions matches
exactly three positions, counting its two endpoints, precisely when it
comes from a three-point line. Each such line contributes six ordered pairs.
-/

namespace OMA.R_wp_orchard_planting_problem_R2_H2_R3

open OMA.S_wp_orchard_planting_problem
open Finset
open scoped Classical

/-- The weighted interval problem. X and Y are the prefix weight and weighted
sum. Matching positions can split the interval or extend it on either side.
At least n−3 unordered intervals should fail to have exactly one extra match. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≠ 11 → n ≠ 16 → n ≠ 19 →
    ∀ w v : ℕ → ℝ, (∀ i, i+1 < n → 0 < w i) →
    let X := fun j => ∑ i ∈ range j, w i
    let Y := fun j => ∑ i ∈ range j, w i * v i
    let L := fun z : ℕ × ℕ => (range n).filter (fun k =>
      (Y k - Y z.1)*(X z.2 - X z.1) = (Y z.2 - Y z.1)*(X k - X z.1))
    2*n ≤ ((range n).offDiag.filter (fun z => (L z).card ≠ 3)).card + 6

/-- A single shear works for every pair of distinct points in the configuration. -/
def H2 : Prop :=
  ∀ P : Finset Plane, ∃ t : ℝ,
    let x := fun a : Plane => a 0 + t * a 1
    Set.InjOn x (P : Set Plane) ∧
    ∀ a ∈ P, ∀ b ∈ P, a ≠ b →
      ∀ S : Set Plane, a ∈ S → b ∈ S →
        (Collinear ℝ S ↔ ∀ u ∈ S,
          (u 1 - a 1)*(x b - x a) = (b 1 - a 1)*(x u - x a))

lemma enumeration (P : Finset Plane) (x : Plane → ℝ) (inj : Set.InjOn x (P : Set Plane)) :
    ∃ (d : Plane → ℕ) (q : ℕ → Plane), Set.InjOn d (P : Set Plane) ∧
      P.image d = range P.card ∧ (∀ a ∈ P, q (d a) = a) ∧
      ∀ i, i+1 < P.card → x (q i) < x (q (i+1)) := by
  let A := fun a => P.filter (fun b => x b < x a)
  let d := fun a => (A a).card
  have mono (a b : Plane) (ha : a ∈ P) (lt : x a < x b) : d a < d b := by
    have sub : A a ⊆ A b := by
      intro u hu
      exact mem_filter.mpr ⟨(mem_filter.mp hu).1, (mem_filter.mp hu).2.trans lt⟩
    exact card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨a, mem_filter.mpr ⟨ha, lt⟩, fun h => lt_irrefl _ (mem_filter.mp h).2⟩)
  have di : Set.InjOn d (P : Set Plane) := by
    intro a ha b hb eq
    rcases lt_trichotomy (x a) (x b) with lt|same|gt
    · exact ((mono a b ha lt).ne eq).elim
    · exact inj ha hb same
    · exact ((mono b a hb gt).ne eq.symm).elim
  have full : P.image d = range P.card := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injOn di, card_range])
    intro k hk
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (card_lt_card ((ssubset_iff_of_subset (show A a ⊆ P from
      filter_subset _ _)).mpr ⟨a, ha, fun h => lt_irrefl _ (mem_filter.mp h).2⟩))
  have sur (i) (hi : i < P.card) : ∃ u ∈ P, d u = i :=
    mem_image.mp (by rw [full]; exact mem_range.mpr hi)
  let q := fun i => if hi : i < P.card then (sur i hi).choose else (0 : Plane)
  have key (i) (hi : i < P.card) : q i ∈ P ∧ d (q i) = i := by
    unfold q
    rw [dif_pos hi]
    exact (sur i hi).choose_spec
  refine ⟨d, q, di, full, ?_, ?_⟩
  · intro a ha
    have bound : d a < P.card := mem_range.mp (by rw [← full]; exact mem_image_of_mem _ ha)
    exact di (key _ bound).1 ha (key _ bound).2
  · intro i hi
    obtain ⟨u, a⟩ := key i (by omega)
    obtain ⟨v, b⟩ := key _ hi
    rcases lt_trichotomy (x (q i)) (x (q (i+1))) with h|h|h
    · exact h
    · have eq := congrArg d (inj u v h)
      omega
    · have := mono _ _ v h
      omega

lemma encode (P : Finset Plane) (x : Plane → ℝ) (inj : Set.InjOn x (P : Set Plane)) :
    ∃ (d : Plane → ℕ) (w v : ℕ → ℝ), Set.InjOn d (P : Set Plane) ∧
      P.image d = range P.card ∧ (∀ i, i+1 < P.card → 0 < w i) ∧
      ∀ a ∈ P, ∀ b ∈ P,
        (∑ i ∈ range (d b), w i) - (∑ i ∈ range (d a), w i) = x b - x a ∧
        (∑ i ∈ range (d b), w i*v i) - (∑ i ∈ range (d a), w i*v i) = b 1 - a 1 := by
  obtain ⟨d, q, di, full, inv, inc⟩ := enumeration P x inj
  let w := fun i => x (q (i+1)) - x (q i)
  let v := fun i => (q (i+1) 1 - q i 1) / w i
  have pos (i) (hi : i+1 < P.card) : 0 < w i := sub_pos.mpr (inc i hi)
  have width (a) (ha : a ∈ P) :
      (∑ i ∈ range (d a), w i) = x a - x (q 0) := by
    have t := sum_range_sub (fun i => x (q i)) (d a)
    rw [inv _ ha] at t
    exact t
  have height (a) (ha : a ∈ P) :
      (∑ i ∈ range (d a), w i*v i) = a 1 - q 0 1 := by
    have bound : d a < P.card := mem_range.mp (by rw [← full]; exact mem_image_of_mem _ ha)
    calc
      _ = ∑ i ∈ range (d a), (q (i+1) 1 - q i 1) := by
        apply sum_congr rfl
        intro i hi
        have lt := mem_range.mp hi
        exact mul_div_cancel₀ _ (pos i (by omega)).ne'
      _ = _ := by
        have t := sum_range_sub (fun i => q i 1) (d a)
        rw [inv _ ha] at t
        exact t
  refine ⟨d, w, v, di, full, pos, ?_⟩
  intro a ha b hb
  rw [width _ hb, width _ ha, height _ hb, height _ ha]
  constructor <;> ring

/-- Count ordered pairs exactly. The carrier of every line through a
distinct indexed pair is L at that pair, including both endpoints. -/
lemma ledger (P : Finset Plane) (d : Plane → ℕ) (di : Set.InjOn d (P : Set Plane))
    (full : P.image d = range P.card) (L : ℕ × ℕ → Finset ℕ)
    (sub : ∀ z, L z ⊆ range P.card)
    (ends : ∀ z ∈ (range P.card).offDiag, z.1 ∈ L z ∧ z.2 ∈ L z)
    (test : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ∀ S : Set Plane, S ⊆ P → a ∈ S → b ∈ S →
      (Collinear ℝ S ↔ ∀ u ∈ S, d u ∈ L (d a, d b))) :
    ((range P.card).offDiag.filter (fun z => (L z).card = 3)).card =
      6 * threePointLines P := by
  let F := {T : Finset Plane | T ⊆ P ∧ T.card = 3 ∧ Collinear ℝ (T : Set Plane) ∧
    ∀ u ∈ P, Collinear ℝ (insert u (T : Set Plane)) → u ∈ T}
  have fin : F.Finite := P.powerset.finite_toSet.subset fun T ht => mem_powerset.mpr ht.1
  let E := fin.toFinset
  have ce : E.card = threePointLines P := by
    rw [threePointLines, ← Set.ncard_coe_finset E]
    simp [E, F]
  have mem (T) : T ∈ E ↔ T ∈ F := Set.Finite.mem_toFinset _
  have index (T : Finset Plane) (ht : T ⊆ P) (u : Plane) (hu : u ∈ P) :
      d u ∈ T.image d ↔ u ∈ T := by
    refine ⟨fun h => ?_, mem_image_of_mem d⟩
    obtain ⟨a, ha, eq⟩ := mem_image.mp h
    exact (di (ht ha) hu eq) ▸ ha
  have exactLine (T : Finset Plane) (ht : T ⊆ P) (z : ℕ × ℕ)
      (hz : z ∈ (T.image d).offDiag) :
      (Collinear ℝ (T : Set Plane) ∧
        ∀ u ∈ P, Collinear ℝ (insert u (T : Set Plane)) → u ∈ T) ↔ T.image d = L z := by
    obtain ⟨i, j, ne⟩ := mem_offDiag.mp hz
    obtain ⟨a, ha, ea⟩ := mem_image.mp i
    obtain ⟨b, hb, eb⟩ := mem_image.mp j
    have diff : a ≠ b := by rintro rfl; exact ne (ea.symm.trans eb)
    have zeq : z = (d a, d b) := Prod.ext ea.symm eb.symm
    rw [zeq]
    have pair := test a (ht ha) b (ht hb) diff
    have base := pair T (by exact ht) ha hb
    have extra (u) (hu : u ∈ P) := pair (insert u (T : Set Plane))
      (Set.insert_subset hu (by exact ht)) (Set.mem_insert_of_mem _ ha) (Set.mem_insert_of_mem _ hb)
    constructor
    · rintro ⟨col, maximal⟩
      apply Subset.antisymm
      · intro k hk
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hk
        exact base.mp col u hu
      · intro k hk
        have kr := sub _ hk
        rw [← full] at kr
        obtain ⟨u, hu, rfl⟩ := mem_image.mp kr
        apply mem_image_of_mem
        apply maximal _ hu
        apply (extra _ hu).mpr
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl|h
        · exact hk
        · exact base.mp col v h
    · intro eq
      constructor
      · apply base.mpr
        intro u hu
        rw [← eq]
        exact mem_image_of_mem d hu
      · intro u hu col
        apply (index T ht u hu).mp
        rw [eq]
        exact (extra u hu).mp col u (Set.mem_insert _ _)
  let pairs := fun T : Finset Plane => (T.image d).offDiag
  have dis : (E : Set (Finset Plane)).PairwiseDisjoint pairs := by
    intro T ht U hu ne
    obtain ⟨st, _, colT⟩ := (mem T).mp ht
    obtain ⟨su, _, colU⟩ := (mem U).mp hu
    apply Finset.disjoint_left.mpr
    intro z zt zu
    apply ne
    exact (image_eq_image_iff_of_injOn di st su).mp
      (((exactLine T st z zt).mp colT).trans ((exactLine U su z zu).mp colU).symm)
  have eq : ((range P.card).offDiag.filter (fun z => (L z).card = 3)) =
      E.biUnion pairs := by
    ext z
    constructor
    · intro h
      obtain ⟨hz, three⟩ := mem_filter.mp h
      let T := P.filter (fun a => d a ∈ L z)
      have st : T ⊆ P := filter_subset _ _
      have im : T.image d = L z := by
        ext k
        constructor
        · intro hk
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hk
          exact (mem_filter.mp hu).2
        · intro hk
          have kr := sub z hk
          rw [← full] at kr
          obtain ⟨u, hu, rfl⟩ := mem_image.mp kr
          exact mem_image_of_mem _ (mem_filter.mpr ⟨hu, hk⟩)
      have nc : T.card = 3 := by
        rw [← card_image_of_injOn (di.mono (show (T : Set Plane) ⊆ P from st)), im]
        exact three
      have hz' : z ∈ (T.image d).offDiag := by
        rw [im]
        exact mem_offDiag.mpr ⟨(ends z hz).1, (ends z hz).2, (mem_offDiag.mp hz).2.2⟩
      exact mem_biUnion.mpr ⟨T, (mem T).mpr ⟨st, nc, (exactLine T st z hz').mpr im⟩, hz'⟩
    · intro h
      obtain ⟨T, ht, pair⟩ := mem_biUnion.mp h
      obtain ⟨st, three, col⟩ := (mem T).mp ht
      have im := (exactLine T st z pair).mp col
      obtain ⟨i, j, ne⟩ := mem_offDiag.mp pair
      rw [im] at i j
      refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨sub _ i, sub _ j, ne⟩, ?_⟩
      rw [← im, card_image_of_injOn (di.mono (show (T : Set Plane) ⊆ P from st)), three]
  rw [eq, card_biUnion dis]
  calc
    _ = ∑ _T ∈ E, 6 := by
      apply sum_congr rfl
      intro T ht
      obtain ⟨st, three, _⟩ := (mem T).mp ht
      unfold pairs
      rw [offDiag_card, card_image_of_injOn (di.mono (show (T : Set Plane) ⊆ P from st)), three]
    _ = _ := by simp [ce, Nat.mul_comm]

theorem main : H1 → H2 → OMA.R_wp_orchard_planting_problem_R2.H2 := by
  intro sparse shear P size ex11 ex16 ex19 _
  obtain ⟨t, geom⟩ := shear P
  let x := fun a : Plane => a 0 + t * a 1
  obtain ⟨d, w, v, di, full, pos, diff⟩ := encode P x geom.1
  let X := fun j => ∑ i ∈ range j, w i
  let Y := fun j => ∑ i ∈ range j, w i*v i
  let L := fun z : ℕ × ℕ => (range P.card).filter (fun k =>
    (Y k - Y z.1)*(X z.2 - X z.1) = (Y z.2 - Y z.1)*(X k - X z.1))
  have ends (z) (hz : z ∈ (range P.card).offDiag) : z.1 ∈ L z ∧ z.2 ∈ L z := by
    obtain ⟨i, j, _⟩ := mem_offDiag.mp hz
    exact ⟨mem_filter.mpr ⟨i, by simp⟩, mem_filter.mpr ⟨j, rfl⟩⟩
  have test : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ∀ S : Set Plane, S ⊆ P → a ∈ S → b ∈ S →
      (Collinear ℝ S ↔ ∀ u ∈ S, d u ∈ L (d a, d b)) := by
    intro a ha b hb ne S ss aS bS
    rw [geom.2 a ha b hb ne S aS bS]
    refine forall_congr' fun u => forall_congr' fun hu => ?_
    have hi : d u ∈ range P.card := by rw [← full]; exact mem_image_of_mem _ (ss hu)
    simp only [L, mem_filter, hi, true_and, X, Y, (diff a ha u (ss hu)).1,
      (diff a ha u (ss hu)).2, (diff a ha b hb).1, (diff a ha b hb).2]
    rfl
  have exactCount := ledger P d di full L (fun _ => filter_subset _ _) ends test
  have holes : 2*P.card ≤
      ((range P.card).offDiag.filter (fun z => (L z).card ≠ 3)).card + 6 :=
    sparse _ size ex11 ex16 ex19 w v pos
  have split := card_filter_add_card_filter_not (s := (range P.card).offDiag)
    (fun z => (L z).card = 3)
  rw [exactCount, offDiag_card, card_range] at split
  change 6*threePointLines P +
      ((range P.card).offDiag.filter (fun z => (L z).card ≠ 3)).card =
      P.card * P.card - P.card at split
  have total : P.card ≤ P.card*P.card := Nat.le_mul_of_pos_right _ (by omega)
  have lim : (threePointLines P - 1)*6 ≤ P.card*(P.card-3) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
    omega
  have := (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr lim
  omega

end OMA.R_wp_orchard_planting_problem_R2_H2_R3
