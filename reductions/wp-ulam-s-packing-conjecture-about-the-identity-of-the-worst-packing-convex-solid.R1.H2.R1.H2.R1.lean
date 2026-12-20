import OMAReductions.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1

-- Credit: @ihor-sokoliuk
/-!
Finite configurations and upper packing density.

A finite upper bound on ball coverage extends to infinite packings by
continuity from below. In the other direction, remove copies meeting the
previous shells and retain the copies meeting the new observation ball.
Choosing successively better thresholds realizes the limiting fraction
by one countable packing. No periodicity assumption is used.
-/

namespace OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1_H2_R1

open OMA.S_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid
open MeasureTheory Filter Metric Set
open scoped Classical Topology

/-- Finite upper bound for unit balls, allowing vanishing boundary error. -/
def H1 : Prop :=
  let B := closedBall (0 : E) 1
  ∀ d : ℝ, Real.pi / Real.sqrt 18 < d → ∃ L : ℝ, ∀ R : ℝ, L < R →
    ∀ s : Finset (E ≃ᵢ E),
      (∀ f ∈ s, ∀ g ∈ s, f ≠ g → Disjoint (interior (f '' B)) (interior (g '' B))) →
      volume.real ((⋃ f ∈ s, f '' B) ∩ ball 0 R) ≤ d * volume.real (ball (0 : E) R)

/-- Arbitrarily large finite configurations for the bodies in the parent step. -/
def H2 : Prop := ∀ K : Set E, IsCompact K → Convex ℝ K → (0 : E) ∈ interior K →
    ¬ (∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) →
    ¬ (∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ (⋃ i, φ i '' K) = Set.univ) →
    ∀ d : ℝ, 0 < d → d < Real.pi / Real.sqrt 18 → ∀ L : ℝ, ∃ R > L,
    ∃ s : Finset (E ≃ᵢ E),
      (∀ f ∈ s, ∀ g ∈ s, f ≠ g → Disjoint (interior (f '' K)) (interior (g '' K))) ∧
      d * volume.real (ball (0 : E) R) ≤ volume.real ((⋃ f ∈ s, f '' K) ∩ ball 0 R)

private theorem ball_pos {R : ℝ} (hR : 0 < R) :
    0 < volume.real (ball (0 : E) R) :=
  ENNReal.toReal_pos (measure_ball_pos volume (0 : E) hR).ne' measure_ball_lt_top.ne

theorem ball_growth :
    Tendsto (fun R : ℝ => volume.real (ball (0 : E) R)) atTop atTop := by
  have h : Tendsto (fun R : ℝ => R^3 * volume.real (ball (0 : E) 1)) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).atTop_mul_const (ball_pos zero_lt_one)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [measureReal_def,measureReal_def,Measure.addHaar_ball volume (0 : E) hR,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp [E]

private theorem coverage_bounds (A : Set E) (R : ℝ) :
    0 ≤ volume.real (A ∩ ball 0 R) / volume.real (ball (0 : E) R) ∧
      volume.real (A ∩ ball 0 R) / volume.real (ball (0 : E) R) ≤ 1 := by
  refine ⟨div_nonneg measureReal_nonneg measureReal_nonneg,?_⟩
  by_cases h : 0 < R
  · exact (div_le_one (ball_pos h)).mpr (measureReal_mono inter_subset_right measure_ball_lt_top.ne)
  · simp [show ball (0:E) R = ∅ from ball_eq_empty.mpr (le_of_not_gt h)]

private theorem density_upper (A : Set E) {d : ℝ}
    (h : ∀ᶠ R : ℝ in atTop, volume.real (A ∩ ball 0 R) / volume.real (ball (0:E) R) ≤ d) :
    upperDensity A ≤ d := by
  rw [upperDensity,limsup_eq]
  refine csInf_le ⟨0,?_⟩ h
  intro a ha
  obtain ⟨R,hR⟩ := (eventually_atTop.mp ha)
  exact (coverage_bounds A R).1.trans (hR _ le_rfl)

private theorem bounded_densities (K : Set E) :
    BddAbove {d | ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ d = upperDensity (⋃ i, φ i '' K)} := by
  refine ⟨1,?_⟩
  rintro d ⟨φ,_,rfl⟩
  exact density_upper _ (Eventually.of_forall fun R => (coverage_bounds _ R).2)

theorem finite_upper (K : Set E) (d L : ℝ) (hd : 0 ≤ d)
    (h : ∀ R : ℝ, L < R → ∀ s : Finset (E ≃ᵢ E),
      (∀ f ∈ s, ∀ g ∈ s, f ≠ g → Disjoint (interior (f '' K)) (interior (g '' K))) →
      volume.real ((⋃ f ∈ s, f '' K) ∩ ball 0 R) ≤ d * volume.real (ball (0:E) R)) :
    packingDensity K ≤ d := by
  refine Real.sSup_le ?_ hd
  rintro _ ⟨φ,hφ,rfl⟩
  apply density_upper
  filter_upwards [eventually_gt_atTop L,eventually_gt_atTop (0:ℝ)] with R hL hR
  apply (div_le_iff₀ (ball_pos hR)).mpr
  let S (j : ℕ) := (Finset.range j).image φ
  let A (j : ℕ) := (⋃ f ∈ S j, f '' K) ∩ ball 0 R
  have hm : Monotone A := by
    intro i j hij
    exact inter_subset_inter_left _ (iUnion₂_mono' fun f hf =>
      ⟨f,Finset.image_mono φ (Finset.range_mono hij) hf,Subset.rfl⟩)
  have eq : ((⋃ i, φ i '' K) ∩ ball 0 R) = ⋃ j, A j := by
    ext x
    simp only [A,S,mem_inter_iff,mem_iUnion,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨⟨i,hi⟩,hr⟩
      exact ⟨i+1,⟨φ i,⟨i,by omega,rfl⟩,hi⟩,hr⟩
    · rintro ⟨j,⟨_,⟨i,_,rfl⟩,hi⟩,hr⟩
      exact ⟨⟨i,hi⟩,hr⟩
  have hdR := mul_nonneg hd (ball_pos hR).le
  rw [eq,measureReal_def,hm.measure_iUnion]
  apply ENNReal.toReal_le_of_le_ofReal hdR
  apply iSup_le
  intro j
  have hfin : volume (A j) ≠ ⊤ := (measure_mono inter_subset_right |>.trans_lt measure_ball_lt_top).ne
  apply (ENNReal.le_ofReal_iff_toReal_le hfin hdR).mpr
  apply h R hL (S j)
  intro f hf g hg hfg
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hg
  exact hφ _ _ (fun e => hfg (congrArg φ e))

private theorem copy_bound {K : Set E} (hK : IsCompact K) (f : E ≃ᵢ E)
    {R : ℝ} (h : (f '' K ∩ ball 0 R).Nonempty) : f '' K ⊆ ball 0 (R+diam K) := by
  obtain ⟨_,⟨y,hy,rfl⟩,hr⟩ := h
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_ball] at hr ⊢
  have hd : dist (f x) (f y) ≤ diam K := by
    rw [f.dist_eq]
    exact dist_le_diam_of_mem hK.isBounded hx hy
  linarith [dist_triangle (f x) (f y) (0:E)]

theorem extract_shell (K : Set E) (hK : IsCompact K) (d : ℝ)
    (h : ∀ b : ℝ, 0 < b → b < d → ∀ L : ℝ, ∃ R > L, ∃ s : Finset (E ≃ᵢ E),
      (∀ f ∈ s, ∀ g ∈ s, f ≠ g → Disjoint (interior (f '' K)) (interior (g '' K))) ∧
      b * volume.real (ball (0:E) R) ≤ volume.real ((⋃ f ∈ s, f '' K) ∩ ball 0 R))
    (a : ℝ) (ha : 0 < a) (had : a < d) (l : ℝ) :
    ∃ R : ℝ, ∃ s : Finset (E ≃ᵢ E), l + 1 < R ∧ 0 < R ∧ s.Nonempty ∧
      (∀ f ∈ s, ∀ g ∈ s, f ≠ g → Disjoint (interior (f '' K)) (interior (g '' K))) ∧
      (∀ f ∈ s, Disjoint (f '' K) (ball 0 l) ∧ f '' K ⊆ ball 0 (R+diam K)) ∧
      a * volume.real (ball (0:E) R) ≤ volume.real ((⋃ f ∈ s, f '' K) ∩ ball 0 R) := by
  obtain ⟨b,hab,hbd⟩ := exists_between had
  have hloss : ∀ᶠ R : ℝ in atTop, volume.real (ball (0:E) (l+diam K)) ≤
      (b-a) * volume.real (ball (0:E) R) :=
    (ball_growth.const_mul_atTop (sub_pos.mpr hab)).eventually (eventually_ge_atTop _)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hloss
  obtain ⟨R,hR,s,hs,hvol⟩ := h b (ha.trans hab) hbd (max M (max 0 (l+1)))
  obtain ⟨hm,hpos,hlarge⟩ := (max_lt_iff.mp hR).imp_right max_lt_iff.mp
  let t := s.filter (fun f : E ≃ᵢ E => Disjoint (f '' K) (ball 0 l) ∧ (f '' K ∩ ball 0 R).Nonempty)
  let C := (⋃ f ∈ t, f '' K) ∩ ball 0 R
  have hsub : ((⋃ f ∈ s, f '' K) ∩ ball 0 R) ⊆ C ∪ ball 0 (l+diam K) := by
    rintro x ⟨hx,hr⟩
    obtain ⟨f,hf,hx⟩ := mem_iUnion₂.mp hx
    by_cases e : Disjoint (f '' K) (ball 0 l)
    · left
      have ft : f ∈ t := Finset.mem_filter.mpr ⟨hf,e,x,hx,hr⟩
      exact ⟨mem_iUnion₂.mpr ⟨f,ft,hx⟩,hr⟩
    · exact Or.inr (copy_bound hK f (Set.not_disjoint_iff_nonempty_inter.mp e) hx)
  have hCfin : volume C < ⊤ :=
    (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  have hv := (measureReal_mono (μ := volume) hsub
    (measure_union_lt_top hCfin measure_ball_lt_top).ne).trans (measureReal_union_le _ _)
  have hg : a * volume.real (ball (0:E) R) ≤ volume.real C := by
    linarith [hM R hm.le]
  have hn : t.Nonempty := by
    by_contra he
    have hz : C = ∅ := by simp [C,Finset.not_nonempty_iff_eq_empty.mp he]
    rw [hz,measureReal_empty] at hg
    exact (not_le_of_gt (mul_pos ha (ball_pos hpos))) hg
  refine ⟨R,t,hlarge,hpos,hn,?_,?_,hg⟩
  · exact fun f hf g hg' => hs f (Finset.mem_filter.mp hf).1 g (Finset.mem_filter.mp hg').1
  · intro f hf
    obtain ⟨_,he,hm'⟩ := Finset.mem_filter.mp hf
    exact ⟨he,copy_bound hK f hm'⟩

private theorem assemble (K : Set E) (s : ℕ → Finset (E ≃ᵢ E))
    (hne : ∀ i, (s i).Nonempty)
    (within : ∀ i, ∀ f ∈ s i, ∀ g ∈ s i, f ≠ g →
      Disjoint (interior (f '' K)) (interior (g '' K)))
    (across : ∀ i j, i < j → ∀ f ∈ s i, ∀ g ∈ s j, Disjoint (f '' K) (g '' K)) :
    ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧
      ∀ i, (⋃ f ∈ s i, f '' K) ⊆ ⋃ j, φ j '' K := by
  let I := Σ i, ↥(s i)
  have surj : Function.Surjective (fun x : I => x.1) := by
    intro i
    obtain ⟨f,hf⟩ := hne i
    exact ⟨⟨i,⟨f,hf⟩⟩,rfl⟩
  let : Infinite I := Infinite.of_surjective _ surj
  let := Classical.choice (nonempty_denumerable I)
  let e : ℕ ≃ I := (Denumerable.eqv I).symm
  let F : I → E ≃ᵢ E := fun x => x.2.val
  have compat : ∀ x y : I, x ≠ y → Disjoint (interior (F x '' K)) (interior (F y '' K)) := by
    rintro ⟨i,f⟩ ⟨j,g⟩ h
    rcases lt_trichotomy i j with hij|rfl|hji
    · exact (across i j hij f.val f.property g.val g.property).mono
        interior_subset interior_subset
    · exact within i f.val f.property g.val g.property
        (fun he => h (congrArg (Sigma.mk i) (Subtype.ext he)))
    · exact (across j i hji g.val g.property f.val f.property).symm.mono
        interior_subset interior_subset
  refine ⟨fun j => F (e j), fun i j hij => compat _ _ (e.injective.ne hij),?_⟩
  intro i x hx
  obtain ⟨f,hf,hx⟩ := mem_iUnion₂.mp hx
  refine mem_iUnion.mpr ⟨e.symm ⟨i,⟨f,hf⟩⟩,?_⟩
  dsimp only
  rw [e.apply_symm_apply]
  exact hx

private theorem subsequence_lower (A : Set E) (d : ℝ) (a R : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 d)) (hr : Tendsto R atTop atTop)
    (hp : ∀ n, 0 < R n)
    (h : ∀ n, a n * volume.real (ball (0:E) (R n)) ≤ volume.real (A ∩ ball 0 (R n))) :
    d ≤ upperDensity A := by
  rw [upperDensity,limsup_eq]
  refine le_csInf ⟨1,Eventually.of_forall fun r => (coverage_bounds A r).2⟩ ?_
  intro b hb
  apply le_of_tendsto ha
  filter_upwards [hr.eventually hb] with n hn
  exact ((le_div_iff₀ (ball_pos (hp n))).mpr (h n)).trans hn

/-- Arbitrarily large finite configurations at every smaller positive
threshold produce a single packing of upper density at least the target. -/
theorem realize (K : Set E) (hK : IsCompact K) (d : ℝ) (hd : 0 < d)
    (h : ∀ b : ℝ, 0 < b → b < d → ∀ L : ℝ, ∃ R > L, ∃ s : Finset (E ≃ᵢ E),
      (∀ f ∈ s, ∀ g ∈ s, f ≠ g → Disjoint (interior (f '' K)) (interior (g '' K))) ∧
      b * volume.real (ball (0:E) R) ≤ volume.real ((⋃ f ∈ s, f '' K) ∩ ball 0 R)) :
    ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ d ≤ upperDensity (⋃ i, φ i '' K) := by
  obtain ⟨a,_,ha,hat⟩ := exists_seq_strictMono_tendsto' hd
  choose r t hr hp hn hs hb hv using
    fun (i : ℕ) (l : ℝ) => extract_shell K hK d h (a i) (ha i).1 (ha i).2 l
  let l : ℕ → ℝ := Nat.rec 0 (fun i z => r i z + diam K)
  let R (i : ℕ) := r i (l i)
  let s (i : ℕ) := t i (l i)
  have succ (i : ℕ) : l (i+1) = R i + diam K := rfl
  have grow (i : ℕ) : l i + 1 < R i := hr i (l i)
  have inc : Monotone l := by
    apply monotone_nat_of_le_succ
    intro i
    rw [succ]
    linarith [grow i,diam_nonneg (s := K)]
  have hnat (i : ℕ) : (i:ℝ) ≤ l i := by
    induction i with
    | zero => exact le_of_eq (by norm_num [l])
    | succ i ih =>
      rw [succ,Nat.cast_succ]
      linarith [grow i,diam_nonneg (s := K)]
  have hr' : Tendsto R atTop atTop := tendsto_atTop_mono
    (fun i => by linarith [hnat i,grow i]) tendsto_natCast_atTop_atTop
  have disj : ∀ i j, i < j → ∀ f ∈ s i, ∀ g ∈ s j, Disjoint (f '' K) (g '' K) := by
    intro i j hij f hf g hg
    have hle : R i + diam K ≤ l j := by rw [← succ]; exact inc hij
    exact (hb j (l j) g hg).1.symm.mono_left
      ((hb i (l i) f hf).2.trans (ball_subset_ball hle))
  obtain ⟨φ,hφ,hsub⟩ := assemble K s (fun i => hn i _) (fun i => hs i _) disj
  refine ⟨φ,hφ,subsequence_lower _ d a R hat hr' (fun i => hp i _) ?_⟩
  intro i
  exact (hv i (l i)).trans (measureReal_mono (inter_subset_inter_left _ (hsub i))
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne)

theorem finite_witness (K : Set E) (b : ℝ) (hb : 0 < b) (hd : b < packingDensity K)
    (L : ℝ) :
    ∃ R > L, ∃ s : Finset (E ≃ᵢ E),
      (∀ f ∈ s, ∀ g ∈ s, f ≠ g → Disjoint (interior (f '' K)) (interior (g '' K))) ∧
      b * volume.real (ball (0:E) R) ≤ volume.real ((⋃ f ∈ s, f '' K) ∩ ball 0 R) := by
  by_contra! he
  exact (not_le_of_gt hd) (finite_upper K b L hb.le
    (fun R hR s hs => (he R hR s hs).le))

/-- With the upper-density convention in the original statement, every
positive optimal density for a compact set is attained by one packing. -/
theorem attained (K : Set E) (hK : IsCompact K) (hd : 0 < packingDensity K) :
    ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ upperDensity (⋃ i, φ i '' K) = packingDensity K := by
  obtain ⟨φ,hφ,hlo⟩ := realize K hK _ hd (finite_witness K)
  exact ⟨φ,hφ,le_antisymm (le_csSup (bounded_densities K) ⟨φ,hφ,rfl⟩) hlo⟩

theorem main : H1 → H2 → OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1.H2 := by
  intro h1 h2 K hK hconv h0 hasym htile
  have hp : 0 < Real.pi / Real.sqrt 18 := by positivity
  have upper : packingDensity (closedBall (0:E) 1) ≤ Real.pi / Real.sqrt 18 := by
    by_contra! h
    obtain ⟨b,hb,hlt⟩ := exists_between h
    obtain ⟨L,hL⟩ := h1 b hb
    exact (not_le_of_gt hlt) (finite_upper _ b L (hp.trans hb).le hL)
  obtain ⟨φ,hφ,hlo⟩ := realize K hK _ hp (h2 K hK hconv h0 hasym htile)
  exact upper.trans (hlo.trans (le_csSup (bounded_densities K) ⟨φ,hφ,rfl⟩))

end OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1_H2_R1
