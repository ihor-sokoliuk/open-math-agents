import OMAReductions.R_wp_hadwiger_conjecture_R1

-- Reduction wp-hadwiger-conjecture.R1.H2.R3 of Hadwiger conjecture
-- Credit: @ihor-sokoliuk

/-!
An antipodal set and a finite hypergraph version of the covering problem.

For a fixed ratio r, the feasible translations at p form the compact convex set p - rK.
Helly's theorem turns local tests of at most n+1 points per color into a cover of the
sample. Compactness of the space of translation tuples gives a cover of the whole body,
with no increase of the prescribed ratio. The finite colorings need not agree on overlaps.
For a maximal pair obstruction, disjoint open half-copies exhaust the interior volume.
The closed copies therefore tile the body. Every extreme point is one of their centers,
so Krein–Milman reduces the equality case to the finite hull in H1.
-/

namespace OMA.R_wp_hadwiger_conjecture_R1_H2_R3

open OMA.S_wp_hadwiger_conjecture

/-- Classify the antipodal polytopes with a complete half-size self-tiling. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ p : (Fin n → Bool) → Fin n → ℝ,
    let K := convexHull ℝ (Set.range p)
    (interior K).Nonempty →
    (∀ i j, i ≠ j → ∀ x ∈ K, ∀ y ∈ K, ∀ r : ℝ, 0 < r → r < 1 →
      p i - p j ≠ r • (x - y)) →
    K ⊆ ⋃ i, AffineMap.homothety (p i) (2 : ℝ)⁻¹ '' K → IsParallelepiped K

/-- In the absence of a maximal pair obstruction, color each finite sample so that
every monochromatic test of size at most n+1 fits at one prescribed ratio. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ K : Set (Fin n → ℝ), IsCompact K → Convex ℝ K →
    (interior K).Nonempty →
    (¬ ∃ p : (Fin n → Bool) → K, ∀ i j, i ≠ j → ∀ x ∈ K, ∀ y ∈ K,
      ∀ r : ℝ, 0 < r → r < 1 → (p i).val - (p j).val ≠ r • (x - y)) →
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ P : Finset K, ∃ c : K → Fin (2 ^ n - 1),
      ∀ i, ∀ A ⊆ P.filter (fun p => c p = i), A.card ≤ n + 1 →
        ∃ v : Fin n → ℝ, ∀ p ∈ A, v ∈ (fun x => p.val - r • x) '' K

/-- The test set for one point is a reflected translate of a scaled copy of K. -/
theorem convex_translations {n : ℕ} {K : Set (Fin n → ℝ)} (hK : Convex ℝ K)
    (p : Fin n → ℝ) (r : ℝ) : Convex ℝ ((fun x => p - r • x) '' K) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hK hx hy ha hb hab, ?_⟩
  calc
    p - r • (a • x + b • y) = (a + b) • p - r • (a • x + b • y) := by
      rw [hab, one_smul]
    _ = _ := by module

/-- A finite sample with compatible tests has simultaneous translations in K - rK.
Empty color classes may reuse an arbitrary translation in that compact set. -/
theorem simultaneous_translations {n m : ℕ} {K : Set (Fin n → ℝ)}
    (hK : Convex ℝ K) (hne : K.Nonempty) (r : ℝ) (P : Finset K) (c : K → Fin m)
    (ht : ∀ i, ∀ A ⊆ P.filter (fun p => c p = i), A.card ≤ n + 1 →
      ∃ v : Fin n → ℝ, ∀ p ∈ A, v ∈ (fun x => p.val - r • x) '' K) :
    ∃ v : Fin m → Fin n → ℝ,
      (∀ i, v i ∈ (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 - r • z.2) '' (K ×ˢ K)) ∧
      ∀ p ∈ P, v (c p) ∈ (fun x => p.val - r • x) '' K := by
  classical
  let F : K → Set (Fin n → ℝ) := fun p => (fun x => p.val - r • x) '' K
  have hi (i : Fin m) : ∃ w : Fin n → ℝ,
      w ∈ (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 - r • z.2) '' (K ×ˢ K) ∧
      ∀ p ∈ P.filter (fun p => c p = i), w ∈ F p := by
    by_cases he : (P.filter (fun p => c p = i)).Nonempty
    · have ht' : (⋂ p ∈ P.filter (fun p => c p = i), F p).Nonempty := by
        apply Convex.helly_theorem' (𝕜 := ℝ) (fun p _ => convex_translations hK p.val r)
        intro A hA hcard
        obtain ⟨w, hw⟩ := ht i A hA (by simpa using hcard)
        exact ⟨w, Set.mem_iInter₂.mpr hw⟩
      obtain ⟨w, hw⟩ := ht'
      obtain ⟨p, hp⟩ := he
      obtain ⟨x, hx, heq⟩ := Set.mem_iInter₂.mp hw p hp
      exact ⟨w, ⟨(p.val, x), ⟨p.property, hx⟩, heq⟩, Set.mem_iInter₂.mp hw⟩
    · obtain ⟨x, hx⟩ := hne
      exact ⟨x - r • x, ⟨(x, x), ⟨hx, hx⟩, rfl⟩, fun p hp => (he ⟨p, hp⟩).elim⟩
  choose v hv hv' using hi
  exact ⟨v, hv, fun p hp => hv' (c p) p (Finset.mem_filter.mpr ⟨hp, rfl⟩)⟩

/-- Compactness upgrades independent finite colorings to one exact-ratio global cover. -/
theorem local_coloring_iff {n m : ℕ} {K : Set (Fin n → ℝ)}
    (hc : IsCompact K) (hK : Convex ℝ K) (hne : K.Nonempty) (r : ℝ) :
    (∀ P : Finset K, ∃ c : K → Fin m,
      ∀ i, ∀ A ⊆ P.filter (fun p => c p = i), A.card ≤ n + 1 →
        ∃ v : Fin n → ℝ, ∀ p ∈ A, v ∈ (fun x => p.val - r • x) '' K) ↔
    ∃ v : Fin m → Fin n → ℝ, K ⊆ ⋃ i, (fun x => r • x + v i) '' K := by
  classical
  constructor
  · intro h
    let D := (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 - r • z.2) '' (K ×ˢ K)
    have hd : IsCompact D := (hc.prod hc).image (by fun_prop)
    let T : K → Set (Fin m → Fin n → ℝ) := fun p =>
      ⋃ i : Fin m, (fun v : Fin m → Fin n → ℝ => v i) ⁻¹' ((fun x => p.val - r • x) '' K)
    have ht (p : K) : IsClosed (T p) :=
      isClosed_iUnion_of_finite fun i =>
        (hc.image (show Continuous (fun x => p.val - r • x) by fun_prop)).isClosed.preimage
          (continuous_apply i)
    have hh : IsCompact {v : Fin m → Fin n → ℝ | ∀ i, v i ∈ D} :=
      isCompact_pi_infinite fun _ => hd
    have hf (P : Finset K) :
        ({v : Fin m → Fin n → ℝ | ∀ i, v i ∈ D} ∩ ⋂ p ∈ P, T p).Nonempty := by
      obtain ⟨c, ht'⟩ := h P
      obtain ⟨v, hv, hv'⟩ := simultaneous_translations hK hne r P c ht'
      exact ⟨v, hv, Set.mem_iInter₂.mpr fun p hp => Set.mem_iUnion.mpr ⟨c p, hv' p hp⟩⟩
    obtain ⟨v, _, hcov⟩ := hh.inter_iInter_nonempty T ht hf
    refine ⟨v, fun p hp => ?_⟩
    obtain ⟨i, x, hx, heq⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hcov ⟨p, hp⟩)
    change p - r • x = v i at heq
    exact Set.mem_iUnion.mpr ⟨i, x, hx, by rw [← heq]; simp⟩
  · rintro ⟨v, hv⟩ P
    have h (p : K) : ∃ i, v i ∈ (fun x => p.val - r • x) '' K := by
      obtain ⟨i, x, hx, heq⟩ := Set.mem_iUnion.mp (hv p.property)
      exact ⟨i, x, hx, by rw [← heq]; simp⟩
    choose c hc' using h
    refine ⟨c, fun i A hA _ => ⟨v i, fun p hp => ?_⟩⟩
    rw [← (Finset.mem_filter.mp (hA hp)).2]
    exact hc' p

/-- A pair obstruction forces a distinct copy for each of the indexed points. -/
theorem obstruction_lower {n m : ℕ} {K : Set (Fin n → ℝ)} (p : (Fin n → Bool) → K)
    (hp : ∀ i j, i ≠ j → ∀ x ∈ K, ∀ y ∈ K, ∀ r : ℝ, 0 < r → r < 1 →
      (p i).val - (p j).val ≠ r • (x - y)) (hcov : CoveredBy K m) : 2 ^ n ≤ m := by
  classical
  obtain ⟨s, v, hs, hv⟩ := hcov
  have ht (i : Fin n → Bool) : ∃ k, ∃ x ∈ K, s k • x + v k = (p i).val :=
    Set.mem_iUnion.mp (hv (p i).property)
  choose c x hx hx' using ht
  have hc : Function.Injective c := by
    intro i j hij
    by_contra hne
    apply hp i j hne (x i) (hx i) (x j) (hx j) (s (c j)) (hs _).1 (hs _).2
    rw [← hx' i, ← hx' j, hij, add_sub_add_right_eq_sub, smul_sub]
  simpa using Fintype.card_le_of_injective c hc

/-- Binary vertices of any affine cube supply a pair obstruction. -/
theorem cube_obstruction {n : ℕ} {K : Set (Fin n → ℝ)} (h : IsParallelepiped K) :
    ∃ p : (Fin n → Bool) → K, ∀ i j, i ≠ j → ∀ x ∈ K, ∀ y ∈ K,
      ∀ r : ℝ, 0 < r → r < 1 → (p i).val - (p j).val ≠ r • (x - y) := by
  obtain ⟨f, rfl⟩ := h
  let b : (Fin n → Bool) → Fin n → ℝ := fun i k => if i k then 1 else 0
  have hb (i : Fin n → Bool) (k : Fin n) : b i k ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [b]
    split <;> norm_num
  refine ⟨fun i => ⟨f (b i), b i, hb i, rfl⟩, ?_⟩
  rintro i j hij _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ r hr hr' heq
  have hf (x y : Fin n → ℝ) : f.linear (x - y) = f x - f y :=
    f.toAffineMap.linearMap_vsub x y
  have he : b i - b j = r • (x - y) := by
    apply f.linear.injective
    rw [map_smul, hf, hf]
    exact heq
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hij
  have ek := congrFun he k
  have hx' := hx k
  have hy' := hy k
  simp only [Set.mem_Icc] at hx' hy'
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, b] at ek
  cases hi : i k <;> cases hj : j k <;> simp [hi, hj] at hk ek <;> nlinarith

/-- The dyadic half-cubes transport by preservation of midpoints. -/
theorem cube_cover {n : ℕ} {K : Set (Fin n → ℝ)} (h : IsParallelepiped K) :
    CoveredBy K (2 ^ n) := by
  classical
  obtain ⟨f, rfl⟩ := h
  let b : (Fin n → Bool) → Fin n → ℝ := fun i k => if i k then 1 else 0
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := Fintype.equivOfCardEq (by simp)
  refine ⟨fun _ => 1 / 2, fun i => (1 / 2 : ℝ) • f (b (e i)), fun _ => by norm_num, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  let j : Fin n → Bool := fun k => decide (1 / 2 ≤ x k)
  let z : Fin n → ℝ := fun k => 2 * x k - b j k
  have hz (k : Fin n) : z k ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hl, hu⟩ := hx k
    simp only [z, b, j, decide_eq_true_eq, Set.mem_Icc]
    split <;> constructor <;> linarith
  have he : midpoint ℝ z (b j) = x := by
    rw [midpoint_eq_smul_add]
    funext k
    simp only [Pi.smul_apply, Pi.add_apply, z, smul_eq_mul, invOf_eq_inv]
    ring
  refine Set.mem_iUnion.mpr ⟨e.symm j, f z, ⟨z, hz, rfl⟩, ?_⟩
  have hf := f.map_midpoint z (b j)
  rw [he, midpoint_eq_smul_add, invOf_eq_inv, smul_add] at hf
  simpa only [e.apply_symm_apply, one_div] using hf.symm

open AffineMap MeasureTheory Filter
open scoped Topology

theorem half_formula {n : ℕ} (x y : Fin n → ℝ) :
    homothety x (2 : ℝ)⁻¹ y = (2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y := by
  rw [homothety_apply, vsub_eq_sub, vadd_eq_add]
  module

/-- Overlap of two half-size interiors would allow a strict common copy. -/
theorem disjoint_half_copies {n : ℕ} {K : Set (Fin n → ℝ)} {x y : Fin n → ℝ}
    (h : ∀ a ∈ K, ∀ b ∈ K, ∀ r : ℝ, 0 < r → r < 1 → x - y ≠ r • (a - b)) :
    Disjoint (homothety x (2 : ℝ)⁻¹ '' interior K)
      (homothety y (2 : ℝ)⁻¹ '' interior K) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨b, hb, rfl⟩ ⟨a, ha, heq⟩
  have hxy : x - y = a - b := by
    rw [half_formula, half_formula] at heq
    linear_combination (norm := module) (-2 : ℝ) • heq
  have ht : ∀ᶠ t in 𝓝[>] (1 : ℝ), homothety b t a ∈ K :=
    (eventually_homothety_mem_of_mem_interior ℝ b ha).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hta, ht1⟩ := (ht.and self_mem_nhdsWithin).exists
  change (1 : ℝ) < t at ht1
  have ht0 : 0 < t := by linarith
  apply h _ hta _ (interior_subset hb) t⁻¹ (inv_pos.mpr ht0) (inv_lt_one_of_one_lt₀ ht1)
  rw [hxy, homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
    inv_smul_smul₀ ht0.ne']

/-- Exactly 2^n disjoint open half-copies exhaust the volume of the interior. -/
theorem half_volume {n : ℕ} {K : Set (Fin n → ℝ)} (p : (Fin n → Bool) → K)
    (hp : ∀ i j, i ≠ j → ∀ x ∈ K, ∀ y ∈ K, ∀ r : ℝ, 0 < r → r < 1 →
      (p i).val - (p j).val ≠ r • (x - y)) :
    volume (⋃ i, homothety (p i).val (2 : ℝ)⁻¹ '' interior K) = volume (interior K) := by
  rw [measure_iUnion (fun i j hij => disjoint_half_copies (hp i j hij))
      (fun i => (homothety_isOpenMap _ _ (by norm_num) _ isOpen_interior).measurableSet),
    tsum_fintype]
  simp only [Measure.addHaar_image_homothety, Module.finrank_pi, Fintype.card_fin,
    abs_of_nonneg (show 0 ≤ ((2 : ℝ)⁻¹) ^ n by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [ENNReal.ofReal_ofNat, ← mul_assoc, ← ENNReal.inv_pow,
    ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

/-- Volume saturation gives an actual self-tiling, including all the boundary. -/
theorem maximal_obstruction_tiles {n : ℕ} {K : Set (Fin n → ℝ)}
    (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    (p : (Fin n → Bool) → K)
    (hp : ∀ i j, i ≠ j → ∀ x ∈ K, ∀ y ∈ K, ∀ r : ℝ, 0 < r → r < 1 →
      (p i).val - (p j).val ≠ r • (x - y)) :
    K ⊆ ⋃ i, homothety (p i).val (2 : ℝ)⁻¹ '' K := by
  let U := ⋃ i, homothety (p i).val (2 : ℝ)⁻¹ '' interior K
  let C := ⋃ i, homothety (p i).val (2 : ℝ)⁻¹ '' K
  have hu : U ⊆ interior K := by
    intro z hz
    obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hz
    rw [half_formula]
    exact hv.combo_self_interior_mem_interior (p i).property hy
      (by norm_num) (by norm_num) (by norm_num)
  have hou : IsOpen U := isOpen_iUnion fun i =>
    homothety_isOpenMap _ _ (by norm_num) _ isOpen_interior
  have hcc : IsClosed C := isClosed_iUnion_of_finite fun i =>
    (hc.image (homothety_continuous _ _)).isClosed
  have huc : U ⊆ C := Set.iUnion_mono fun i => Set.image_mono interior_subset
  have hzero : volume (interior K \ U) = 0 := by
    rw [measure_sdiff hu hou.nullMeasurableSet
      ((measure_mono hu).trans_lt ((measure_mono interior_subset).trans_lt
        hc.measure_lt_top)).ne]
    exact tsub_eq_zero_iff_le.mpr (half_volume p hp).ge
  have hsub : interior K ⊆ C := by
    intro z hz
    by_contra hz'
    have hpos := (isOpen_interior.sdiff hcc).measure_pos volume
      (show (interior K \ C).Nonempty from ⟨z, hz, hz'⟩)
    exact hpos.ne' (measure_mono_null (Set.sdiff_subset_sdiff_right huc) hzero)
  have hcl := closure_minimal hsub hcc
  rw [hv.closure_interior_eq_closure_of_nonempty_interior hi, hc.isClosed.closure_eq] at hcl
  exact hcl

/-- Every extreme point is one of the centers, hence K is their convex hull. -/
theorem tiled_hull {n : ℕ} {K : Set (Fin n → ℝ)} (hc : IsCompact K) (hv : Convex ℝ K)
    (p : (Fin n → Bool) → K) (ht : K ⊆ ⋃ i, homothety (p i).val (2 : ℝ)⁻¹ '' K) :
    K = convexHull ℝ (Set.range fun i => (p i).val) := by
  have he : K.extremePoints ℝ ⊆ Set.range fun i => (p i).val := by
    intro x hx
    obtain ⟨hxK, hex⟩ := mem_extremePoints_iff_left.mp hx
    obtain ⟨i, y, hy, heq⟩ := Set.mem_iUnion.mp (ht hxK)
    rw [half_formula] at heq
    exact ⟨i, hex _ (p i).property _ hy
      ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, heq⟩⟩
  refine Set.Subset.antisymm ?_ (convexHull_min (Set.range_subset_iff.mpr fun i =>
    (p i).property) hv)
  have hsub := closure_minimal (convexHull_mono (𝕜 := ℝ) he)
    ((Set.finite_range _).isCompact_convexHull ℝ).isClosed
  rwa [closure_convexHull_extremePoints hc hv] at hsub

/-- Equalize the finitely many scales without increasing the largest scale. -/
theorem uniform_ratio {n m : ℕ} {K : Set (Fin n → ℝ)} (hv : Convex ℝ K) (hne : K.Nonempty)
    (h : CoveredBy K m) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin m → Fin n → ℝ, K ⊆ ⋃ i, (fun x => r • x + v i) '' K := by
  classical
  obtain ⟨s, v, hs, hcov⟩ := h
  obtain ⟨z, hz⟩ := hne
  obtain ⟨i, _⟩ := Set.mem_iUnion.mp (hcov hz)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ s ⟨i, Finset.mem_univ _⟩
  have hr := (hs j).1
  refine ⟨s j, hr, (hs j).2, fun i => v i - (s j - s i) • z, fun p hp => ?_⟩
  obtain ⟨k, x, hx, rfl⟩ := Set.mem_iUnion.mp (hcov hp)
  have ht : s k / s j ≤ 1 := (div_le_one hr).mpr (hj _ (Finset.mem_univ k))
  refine Set.mem_iUnion.mpr ⟨k, _, hv hx hz (div_nonneg (hs k).1.le hr.le)
    (sub_nonneg.mpr ht) (by ring), ?_⟩
  dsimp only
  rw [smul_add, smul_smul, smul_smul, mul_sub, mul_one, mul_div_cancel₀ _ hr.ne']
  abel

/-- The finite test with a single ratio characterizes strict homothetic covers. -/
theorem strict_cover_iff {n m : ℕ} {K : Set (Fin n → ℝ)}
    (hc : IsCompact K) (hv : Convex ℝ K) (hne : K.Nonempty) :
    CoveredBy K m ↔ ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ P : Finset K, ∃ c : K → Fin m,
      ∀ i, ∀ A ⊆ P.filter (fun p => c p = i), A.card ≤ n + 1 →
        ∃ v : Fin n → ℝ, ∀ p ∈ A, v ∈ (fun x => p.val - r • x) '' K := by
  constructor
  · intro h
    obtain ⟨r, hr, hr', hv'⟩ := uniform_ratio hv hne h
    exact ⟨r, hr, hr', (local_coloring_iff hc hv hne r).mpr hv'⟩
  · rintro ⟨r, hr, hr', ht⟩
    obtain ⟨v, hcov⟩ := (local_coloring_iff hc hv hne r).mp ht
    exact ⟨fun _ => r, v, fun _ => ⟨hr, hr'⟩, hcov⟩

theorem extend_cover {n m : ℕ} {K : Set (Fin n → ℝ)} (h : CoveredBy K m) :
    CoveredBy K (m + 1) := by
  obtain ⟨s, v, hs, hv⟩ := h
  refine ⟨Fin.cons (1 / 2) s, Fin.cons 0 v, ?_, fun x hx => ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => norm_num
    | succ i => simpa using hs i
  · obtain ⟨i, y, hy, he⟩ := Set.mem_iUnion.mp (hv hx)
    exact Set.mem_iUnion.mpr ⟨i.succ, y, hy, by simpa using he⟩

theorem main : H1 → H2 → OMA.R_wp_hadwiger_conjecture_R1.H2 := by
  intro h1 h2 n hn K hc hv hi
  have hpos : 0 < 2 ^ n := by positivity
  by_cases h : ∃ p : (Fin n → Bool) → K, ∀ i j, i ≠ j → ∀ x ∈ K, ∀ y ∈ K,
      ∀ r : ℝ, 0 < r → r < 1 → (p i).val - (p j).val ≠ r • (x - y)
  · obtain ⟨p, hp⟩ := h
    have ht := maximal_obstruction_tiles hc hv hi p hp
    have he := tiled_hull hc hv p ht
    have hf := h1 n hn (fun i => (p i).val)
    dsimp only at hf
    rw [← he] at hf
    have hbox := hf hi hp ht
    refine ⟨cube_cover hbox, iff_of_true ?_ hbox⟩
    intro hshort
    have := obstruction_lower p hp hshort
    omega
  · have hshort := (strict_cover_iff hc hv (hi.mono interior_subset)).mpr (h2 n hn K hc hv hi h)
    refine ⟨?_, iff_of_false (not_not.mpr hshort) (fun hbox => h (cube_obstruction hbox))⟩
    have hx := extend_cover hshort
    rwa [Nat.sub_add_cancel hpos] at hx

end OMA.R_wp_hadwiger_conjecture_R1_H2_R3
