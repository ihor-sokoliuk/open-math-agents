import OMAReductions.R_wp_voronoi_diagram_R1
import Mathlib

/-!
# Voronoi cells from generator tests and exposed faces

Credit: @ihor-sokoliuk

The new input specifies an affine transformation and an independent
target lattice. Test only short vectors at each transformed generator.
Every nonempty subset of generators maximizing a common nonzero linear
functional must admit one shared lattice bisector. No covering or
tiling hypothesis is imposed on the target lattice.
-/

namespace OMA.R_wp_voronoi_diagram_R1_H2_R2

open Set

-- Credit: @Dugongue for the lattice-tiling premise in wp-voronoi-diagram.R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/181135
/-- Short-vector inequalities and a common bisector on each exposed
subset of the transformed generating set. -/
def H1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (F : Finset (EuclideanSpace ℝ (Fin d))),
    (interior (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
    (∃ b₀ : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
        (⋃ t ∈ (Submodule.span ℤ (range b₀) : Set (EuclideanSpace ℝ (Fin d))),
            (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) = univ ∧
        ∀ t ∈ Submodule.span ℤ (range b₀),
          ∀ t' ∈ Submodule.span ℤ (range b₀), t ≠ t' →
            Disjoint (interior ((fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))
              (interior ((fun x => t' + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))) →
    ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      let W := A '' (F : Set (EuclideanSpace ℝ (Fin d)))
      let L := Submodule.span ℤ (range b)
      (∀ v ∈ W, ∀ l ∈ L, l ≠ 0 → ‖l‖ ≤ 2 * ‖v‖ → 2 * inner ℝ v l ≤ ‖l‖ ^ 2) ∧
      (∀ S ⊆ W, S.Nonempty →
        (∃ f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
          f ≠ 0 ∧ ∀ v ∈ S, ∀ u ∈ W, f u ≤ f v) →
        ∃ l ∈ L, l ≠ 0 ∧ ∀ v ∈ S, ‖l‖ ≤ 2 * ‖v‖ ∧ 2 * inner ℝ v l = ‖l‖ ^ 2)

/-- Closed sets between the strict and weak lattice half-spaces
must already equal the closed cell. No discreteness is needed. -/
def H2 : Prop :=
  ∀ (d : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    (P : Set (EuclideanSpace ℝ (Fin d))), IsClosed P →
    P ⊆ {x | ∀ l ∈ L, ‖x‖ ≤ ‖x - l‖} →
    (∀ x, (∀ l ∈ L, l ≠ 0 → 2 * inner ℝ x l < ‖l‖ ^ 2) → x ∈ P) →
    P = {x | ∀ l ∈ L, ‖x‖ ≤ ‖x - l‖}

variable {d : ℕ} {W P : Set (EuclideanSpace ℝ (Fin d))}
  {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}

/-- The vectors in the local check at each generator form a finite set. -/
lemma finite_candidates (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (R : ℝ) :
    {l ∈ Submodule.span ℤ (range b) | ‖l‖ ≤ R}.Finite := by
  apply (ZSpan.setFinite_inter b (Metric.isBounded_closedBall
    (x := (0 : EuclideanSpace ℝ (Fin d))) (r := R))).subset
  rintro l ⟨hl, hn⟩
  exact ⟨by simpa [Metric.mem_closedBall] using hn, hl⟩

lemma linear_combo (x y l : EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    2 * inner ℝ (a • x + b • y) l =
      a * (2 * inner ℝ x l) + b * (2 * inner ℝ y l) := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  ring

/-- Long vectors cannot violate the Dirichlet inequality at a given
generator. The remaining inequalities extend by convexity. -/
lemma containment (tests : ∀ v ∈ W, ∀ l ∈ L, l ≠ 0 → ‖l‖ ≤ 2 * ‖v‖ →
    2 * inner ℝ v l ≤ ‖l‖ ^ 2) :
    convexHull ℝ W ⊆ {x | ∀ l ∈ L, ‖x‖ ≤ ‖x - l‖} := by
  intro x hx l hl
  by_cases ne : l = 0
  · simp [ne]
  have ext : convexHull ℝ W ⊆ {u | 2 * inner ℝ u l ≤ ‖l‖ ^ 2} := by
    apply convexHull_min
    · intro v hv
      by_cases hs : ‖l‖ ≤ 2 * ‖v‖
      · exact tests v hv l hl ne hs
      have tri := norm_sub_norm_le l v
      rw [norm_sub_rev] at tri
      have sq := pow_le_pow_left₀ (norm_nonneg v) (show ‖v‖ ≤ ‖v - l‖ by linarith) 2
      rw [norm_sub_sq_real] at sq
      exact show 2 * inner ℝ v l ≤ ‖l‖ ^ 2 by linarith
    · intro u hu v hv a b ha hb hsum
      change 2 * inner ℝ u l ≤ ‖l‖ ^ 2 at hu
      change 2 * inner ℝ v l ≤ ‖l‖ ^ 2 at hv
      change 2 * inner ℝ (a • u + b • v) l ≤ ‖l‖ ^ 2
      rw [linear_combo]
      exact (add_le_add (mul_le_mul_of_nonneg_left hu ha)
        (mul_le_mul_of_nonneg_left hv hb)).trans_eq (by rw [← add_mul, hsum, one_mul])
  have weak : 2 * inner ℝ x l ≤ ‖l‖ ^ 2 := ext hx
  rw [← sq_le_sq₀ (norm_nonneg x) (norm_nonneg (x - l)), norm_sub_sq_real]
  linarith

/-- A point maximizing f on a hull belongs to the convex hull of
the generators attaining that same level. -/
lemma exposed_hull {f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {a : ℝ}
    (bound : ∀ v ∈ W, f v ≤ a) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ convexHull ℝ W) (he : f x = a) :
    x ∈ convexHull ℝ {v ∈ W | f v = a} := by
  let S := {v ∈ W | f v = a}
  have key : convexHull ℝ W ⊆ {y | f y ≤ a ∧ (f y = a → y ∈ convexHull ℝ S)} := by
    apply convexHull_min
    · intro v hv
      exact ⟨bound v hv, fun h ↦ subset_convexHull ℝ S ⟨hv, h⟩⟩
    · rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ r t hr ht hsum
      simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
      have ru := mul_le_mul_of_nonneg_left hu hr
      have tv := mul_le_mul_of_nonneg_left hv ht
      have eq : r * a + t * a = a := by rw [← add_mul, hsum, one_mul]
      refine ⟨(add_le_add ru tv).trans_eq eq, ?_⟩
      intro h
      rcases hr.eq_or_lt with hr | hr
      · have h1 : t = 1 := by linarith
        simp only [← hr, h1, zero_mul, one_mul, zero_add] at h
        simpa [← hr, h1] using hv' h
      rcases ht.eq_or_lt with ht | ht
      · have h1 : r = 1 := by linarith
        simp only [← ht, h1, zero_mul, one_mul, add_zero] at h
        simpa [← ht, h1] using hu' h
      have ueq : f u = a :=
        hu.antisymm (le_of_not_gt fun hlt ↦ by linarith [mul_lt_mul_of_pos_left hlt hr])
      have veq : f v = a :=
        hv.antisymm (le_of_not_gt fun hlt ↦ by linarith [mul_lt_mul_of_pos_left hlt ht])
      exact convex_convexHull ℝ S (hu' ueq) (hv' veq) hr.le ht.le hsum
  exact (key hx).2 he

/-- A supporting functional extracts the relevant subset of the
generating set at every boundary point, including nonsimplicial faces. -/
lemma contact (hclosed : IsClosed (convexHull ℝ W))
    (hint : (interior (convexHull ℝ W)).Nonempty)
    (faces : ∀ S ⊆ W, S.Nonempty →
        (∃ f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
          f ≠ 0 ∧ ∀ v ∈ S, ∀ u ∈ W, f u ≤ f v) →
        ∃ l ∈ L, l ≠ 0 ∧ ∀ v ∈ S, ‖l‖ ≤ 2 * ‖v‖ ∧ 2 * inner ℝ v l = ‖l‖ ^ 2)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier (convexHull ℝ W)) :
    ∃ l ∈ L, l ≠ 0 ∧ 2 * inner ℝ x l = ‖l‖ ^ 2 := by
  have hconv := convex_convexHull ℝ W
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hx.2
  have fne : f ≠ 0 := by
    obtain ⟨p, hp⟩ := hint
    intro hz
    exact (hf p hp).ne (by rw [hz]; rfl)
  have upper : closure (interior (convexHull ℝ W)) ⊆ {v | f v ≤ f x} :=
    closure_minimal (fun v hv ↦ (hf v hv).le) (isClosed_le f.continuous continuous_const)
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint, hclosed.closure_eq] at upper
  have bound : ∀ v ∈ W, f v ≤ f x := fun v hv ↦ upper (subset_convexHull ℝ W hv)
  let S := {v ∈ W | f v = f x}
  have xS : x ∈ convexHull ℝ S := exposed_hull bound (hclosed.frontier_subset hx) rfl
  obtain ⟨l, hl, ne, hits⟩ := faces S (fun _ h ↦ h.1)
    (convexHull_nonempty_iff.mp ⟨x, xS⟩) ⟨f, fne, fun _ hv u hu ↦ (bound u hu).trans_eq hv.2.symm⟩
  refine ⟨l, hl, ne, ?_⟩
  have flat : convexHull ℝ S ⊆ {v | 2 * inner ℝ v l = ‖l‖ ^ 2} := by
    apply convexHull_min (fun v hv ↦ (hits v hv).2)
    intro u hu v hv a b _ _ hsum
    change 2 * inner ℝ u l = ‖l‖ ^ 2 at hu
    change 2 * inner ℝ v l = ‖l‖ ^ 2 at hv
    change 2 * inner ℝ (a • u + b • v) l = ‖l‖ ^ 2
    rw [linear_combo, hu, hv, ← add_mul, hsum, one_mul]
  exact flat xS

/-- Crossing a closed set from its interior to an exterior point
forces an intermediate boundary point. -/
lemma crossing (hc : IsClosed P) {p x : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ interior P) (hx : x ∉ P) :
    ∃ y ∈ segment ℝ p x, y ∈ frontier P := by
  by_contra! miss
  have sep : segment ℝ p x ⊆ interior P ∪ Pᶜ := by
    intro y hy
    by_cases h : y ∈ P
    · exact Or.inl (by by_contra bad; exact miss y hy ⟨subset_closure h, bad⟩)
    · exact Or.inr h
  obtain ⟨_, _, hu, hv⟩ := (convex_segment (𝕜 := ℝ) p x).isPreconnected
    _ _ isOpen_interior hc.isOpen_compl sep
    ⟨p, left_mem_segment ℝ p x, hp⟩ ⟨x, right_mem_segment ℝ p x, hx⟩
  exact hv (interior_subset hu)

/-- A boundary consisting of contacts excludes every missing strict
point, since the segment from an interior point would be strict away
from its starting point. -/
lemma strict_inside (hc : IsClosed P) (hint : (interior P).Nonempty)
    (sub : P ⊆ {x | ∀ l ∈ L, ‖x‖ ≤ ‖x - l‖})
    (hits : ∀ y ∈ frontier P, ∃ l ∈ L, l ≠ 0 ∧ 2 * inner ℝ y l = ‖l‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) (strict : ∀ l ∈ L, l ≠ 0 → 2 * inner ℝ x l < ‖l‖ ^ 2) :
    x ∈ P := by
  by_contra missing
  obtain ⟨p, hp⟩ := hint
  obtain ⟨_, ⟨a, b, ha, hb, hsum, rfl⟩, hy⟩ := crossing hc hp missing
  have pos : 0 < b := by
    rcases hb.eq_or_lt with he | he
    · have h1 : a = 1 := by linarith
      exact (hy.2 (by simpa [← he, h1] using hp)).elim
    · exact he
  obtain ⟨l, hl, ne, eq⟩ := hits _ hy
  have sq := pow_le_pow_left₀ (norm_nonneg p) (sub (interior_subset hp) l hl) 2
  rw [norm_sub_sq_real] at sq
  have weak : 2 * inner ℝ p l ≤ ‖l‖ ^ 2 := by linarith
  rw [linear_combo] at eq
  have lt := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left weak ha)
    (mul_lt_mul_of_pos_left (strict l hl ne) pos)
  rw [← add_mul, hsum, one_mul] at lt
  exact lt.ne eq

open Filter Topology

/-- Near a point, only finitely many constraints can become active.
Thus a point satisfying every nonzero constraint strictly is interior. -/
lemma active (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x - l‖)
    (outside : x ∉ interior {v | ∀ l ∈ Submodule.span ℤ (range b), ‖v‖ ≤ ‖v - l‖}) :
    ∃ l ∈ Submodule.span ℤ (range b), l ≠ 0 ∧ 2 * inner ℝ x l = ‖l‖ ^ 2 := by
  by_contra! miss
  let T := {l ∈ Submodule.span ℤ (range b) | ‖l‖ ≤ 2 * (‖x‖ + 1)}
  have fin : T.Finite := finite_candidates b _
  have near : ∀ᶠ y in 𝓝 x, ∀ l ∈ T, ‖y‖ ≤ ‖y - l‖ := by
    apply fin.eventually_all.mpr
    intro l hl
    by_cases h : l = 0
    · exact Eventually.of_forall (fun _ ↦ by simp [h])
    have lt : ‖x‖ < ‖x - l‖ := by
      refine (hx l hl.1).lt_of_ne ?_
      intro he
      have sq := congrArg (fun r : ℝ ↦ r ^ 2) he
      change ‖x‖ ^ 2 = ‖x - l‖ ^ 2 at sq
      rw [norm_sub_sq_real] at sq
      exact miss l hl.1 h (by linarith)
    have nearlt : ∀ᶠ y in 𝓝 x, ‖y‖ < ‖y - l‖ :=
      (isOpen_lt (f := fun y ↦ ‖y‖) (g := fun y ↦ ‖y - l‖)
        continuous_norm (continuous_id.sub continuous_const).norm).eventually_mem lt
    exact nearlt.mono fun _ hlt ↦ hlt.le
  apply outside
  rw [mem_interior_iff_mem_nhds]
  change ∀ᶠ y in 𝓝 x, ∀ l ∈ Submodule.span ℤ (range b), ‖y‖ ≤ ‖y - l‖
  filter_upwards [near, Metric.ball_mem_nhds x zero_lt_one] with y hn hy
  intro l hl
  by_cases hs : ‖l‖ ≤ 2 * (‖x‖ + 1)
  · exact hn l ⟨hl, hs⟩
  have tri := norm_sub_norm_le l y
  rw [norm_sub_rev] at tri
  linarith [norm_lt_of_mem_ball hy]

/-- Successive midpoints give a simultaneous witness for all
constraints tight on a nonempty finite generating subset. -/
lemma tight_point {S : Set (EuclideanSpace ℝ (Fin d))} (fin : S.Finite) (hne : S.Nonempty) :
    ∃ x ∈ convexHull ℝ S, ∀ l : EuclideanSpace ℝ (Fin d),
      (∀ v ∈ S, 2 * inner ℝ v l ≤ ‖l‖ ^ 2) →
      2 * inner ℝ x l ≤ ‖l‖ ^ 2 ∧
        (2 * inner ℝ x l = ‖l‖ ^ 2 → ∀ v ∈ S, 2 * inner ℝ v l = ‖l‖ ^ 2) := by
  induction S, fin using Set.Finite.induction_on with
  | empty => simp at hne
  | @insert p S _ _ ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨y, hy, ht⟩ := ih hs
      refine ⟨(1 / 2 : ℝ) • p + (1 / 2 : ℝ) • y, ?_, ?_⟩
      · exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (mem_insert _ _))
          (convexHull_mono (subset_insert _ _) hy) (by norm_num) (by norm_num) (by norm_num)
      intro l bound
      have hp := bound p (mem_insert _ _)
      obtain ⟨hw, he⟩ := ht l (fun v hv ↦ bound v (mem_insert_of_mem _ hv))
      rw [linear_combo]
      refine ⟨by linarith, ?_⟩
      intro eq v hv
      rcases mem_insert_iff.mp hv with rfl | hv
      · linarith
      · exact he (by linarith) v hv
    · rw [Set.not_nonempty_iff_eq_empty.mp hs, insert_empty_eq]
      refine ⟨p, subset_convexHull ℝ _ rfl, fun l h ↦ ⟨h p rfl, ?_⟩⟩
      intro eq v hv
      rwa [Set.mem_singleton_iff.mp hv]

/-- A nonzero supporting functional cannot attain its maximum at an
interior point. -/
lemma noninterior {x : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} (ne : f ≠ 0)
    (bound : ∀ y ∈ P, f y ≤ f x) : x ∉ interior P := by
  intro hx
  have ex : ∃ u, f u ≠ 0 := by
    by_contra! h
    exact ne (ContinuousLinearMap.ext h)
  obtain ⟨u, hu⟩ := ex
  let v := (f u)⁻¹ • u
  have hv : f v = 1 := by simp [v, hu]
  have h : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  have lim : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using
      (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨t, ht, hpos⟩ := ((lim.eventually (mem_interior_iff_mem_nhds.mp hx)).and
    eventually_mem_nhdsWithin).exists
  change 0 < t at hpos
  have bad := bound _ ht
  rw [map_add, map_smul, hv, smul_eq_mul, mul_one] at bad
  linarith

/-- Every representation by a lattice cell supplies exactly the
finite certificate, for the same target lattice. -/
lemma necessary (fin : W.Finite) (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (cell : convexHull ℝ W =
        {x | ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x - l‖}) :
    let L := Submodule.span ℤ (range b)
    (∀ v ∈ W, ∀ l ∈ L, l ≠ 0 → ‖l‖ ≤ 2 * ‖v‖ → 2 * inner ℝ v l ≤ ‖l‖ ^ 2) ∧
    (∀ S ⊆ W, S.Nonempty →
        (∃ f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
          f ≠ 0 ∧ ∀ v ∈ S, ∀ u ∈ W, f u ≤ f v) →
        ∃ l ∈ L, l ≠ 0 ∧ ∀ v ∈ S, ‖l‖ ≤ 2 * ‖v‖ ∧ 2 * inner ℝ v l = ‖l‖ ^ 2) := by
  intro L
  have weak (v) (hv : v ∈ W) (l) (hl : l ∈ L) : 2 * inner ℝ v l ≤ ‖l‖ ^ 2 := by
    have h := subset_convexHull ℝ W hv
    rw [cell] at h
    have sq := pow_le_pow_left₀ (norm_nonneg v) (h l hl) 2
    rw [norm_sub_sq_real] at sq
    linarith
  refine ⟨fun v hv l hl _ _ ↦ weak v hv l hl, ?_⟩
  rintro S hs hne ⟨f, ne, hmax⟩
  obtain ⟨x, hx, htight⟩ := tight_point (fin.subset hs) hne
  have max : ∀ y ∈ convexHull ℝ W, f y ≤ f x := by
    intro y hy
    have low : convexHull ℝ S ⊆ {v | f y ≤ f v} := by
      apply convexHull_min _ (convex_halfSpace_ge f.toLinearMap.isLinear _)
      intro v hv
      have all : convexHull ℝ W ⊆ {w | f w ≤ f v} :=
        convexHull_min (fun w hw ↦ hmax v hv w hw) (convex_halfSpace_le f.toLinearMap.isLinear _)
      exact all hy
    exact low hx
  have hi := noninterior ne max
  have mem : x ∈ convexHull ℝ W := convexHull_mono hs hx
  rw [cell] at mem hi
  obtain ⟨l, hl, hne', eq⟩ := active b mem hi
  refine ⟨l, hl, hne', ?_⟩
  intro v hv
  have e := (htight l (fun z hz ↦ weak z (hs hz) l hl)).2 eq v hv
  refine ⟨?_, e⟩
  have heq : ‖v‖ = ‖v - l‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg v) (norm_nonneg (v - l)), norm_sub_sq_real]
    linarith
  have tri := norm_sub_norm_le l v
  rw [norm_sub_rev] at tri
  linarith

theorem main : H1 → H2 → OMA.R_wp_voronoi_diagram_R1.H2 := by
  intro certificate sandwich d hd F hint tile
  obtain ⟨A, b, tests, faces⟩ := certificate d hd F hint tile
  refine ⟨A, b, ?_⟩
  let W := A '' (F : Set (EuclideanSpace ℝ (Fin d)))
  have img : A '' convexHull ℝ (F : Set _) = convexHull ℝ W :=
    A.toAffineMap.image_convexHull _
  have closed : IsClosed (convexHull ℝ W) := (F.finite_toSet.image A).isClosed_convexHull ℝ
  have nonempty : (interior (convexHull ℝ W)).Nonempty := by
    -- Credit: @Dugongue for the homeomorphism rewrite in affineEquiv_tiling.
    -- Source: https://github.com/lefttosolve2/open-math-agents/pull/181135
    let e := A.toContinuousAffineEquiv.toHomeomorph
    have hcoe : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = A := rfl
    rw [← img, ← hcoe, ← e.image_interior]
    exact hint.image e
  rw [img]
  apply sandwich d _ _ closed (containment tests)
  exact strict_inside closed nonempty (containment tests)
    (fun _ hy ↦ contact closed nonempty faces hy)

end OMA.R_wp_voronoi_diagram_R1_H2_R2

