import OMAReductions.R_mo_350793_R1

/-!
# Boundary fibers of a disk uniformization

A compact closed graph and a connected basis on the interior side give
connected cluster sets. On a Jordan curve, a connected set with empty
relative interior has at most one point.
-/

open Set Metric Filter
open scoped Topology

namespace OMA.R_mo_350793_R1_H2_R1

/-- Interior approach neighborhoods at a Jordan boundary point.
We retain the atlas assumptions since the surface itself is not assumed oriented. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (G : Set X) (_hG : IsOpen G) (_hJordan : Nonempty (Circle ≃ₜ ↥(frontier G)))
    (f : OpenPartialHomeomorph ℂ X) (_hs : f.source = ball 0 1) (_ht : f.target = G)
    (A : Set (OpenPartialHomeomorph ℂ X)),
    (∀ x : X, ∃ e ∈ A, x ∈ e.target ∧
      DifferentiableOn ℂ (e.symm ∘ f) (f.source ∩ f ⁻¹' e.target)) →
    (¬ ∃ e : OpenPartialHomeomorph ℂ X,
      closedBall 0 1 ⊆ e.source ∧ e '' ball 0 1 = G ∧ e 0 = f 0 ∧
      (∀ a ∈ A,
        DifferentiableOn ℂ (a.symm ∘ e) (e.source ∩ e ⁻¹' a.target) ∧
        DifferentiableOn ℂ (e.symm ∘ a) (a.source ∩ a ⁻¹' e.target))) →
    ∀ x ∈ frontier G, ∀ W : Set X, IsOpen W → x ∈ W →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ IsPreconnected (G ∩ V)

/-- Weak small-crosscut estimate. Arbitrarily small circles around a given
disk boundary point can be chosen so that their images in the domain
miss one of two fixed neighborhoods. No metric on X is needed. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (G : Set X) (_hG : IsOpen G) (_hJordan : Nonempty (Circle ≃ₜ ↥(frontier G)))
    (f : OpenPartialHomeomorph ℂ X) (_hs : f.source = ball 0 1) (_ht : f.target = G)
    (A : Set (OpenPartialHomeomorph ℂ X)),
    (∀ x : X, ∃ e ∈ A, x ∈ e.target ∧
      DifferentiableOn ℂ (e.symm ∘ f) (f.source ∩ f ⁻¹' e.target)) →
    (¬ ∃ e : OpenPartialHomeomorph ℂ X,
      closedBall 0 1 ⊆ e.source ∧ e '' ball 0 1 = G ∧ e 0 = f 0 ∧
      (∀ a ∈ A,
        DifferentiableOn ℂ (a.symm ∘ e) (e.source ∩ e ⁻¹' a.target) ∧
        DifferentiableOn ℂ (e.symm ∘ a) (a.source ∩ a ⁻¹' e.target))) →
    ∀ z ∈ sphere (0 : ℂ) 1, ∀ x ∈ frontier G, ∀ y ∈ frontier G, x ≠ y →
      ∃ U V : Set X, IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ y ∈ V ∧
        ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
          (Disjoint (f '' (ball 0 1 ∩ sphere z r)) U ∨
           Disjoint (f '' (ball 0 1 ∩ sphere z r)) V)

/-- The maximum modulus principle applied to p^n h. If the boundary values
of h vanish wherever the peak factor has norm above one, h must also
vanish at every interior point where that threshold is exceeded. -/
theorem peak_zero {U : Set ℂ} (bu : Bornology.IsBounded U) {h p : ℂ → ℂ}
    (hh : DiffContOnCl ℂ h U) (hp : Differentiable ℂ p)
    (bd : ∀ w ∈ frontier U, h w = 0 ∨ ‖p w‖ ≤ 1)
    {z : ℂ} (hz : z ∈ U) (high : 1 < ‖p z‖) : h z = 0 := by
  obtain ⟨M,bm⟩ := bu.isCompact_closure.exists_bound_of_continuousOn hh.continuousOn
  by_contra hn
  obtain ⟨n,gt⟩ := pow_unbounded_of_one_lt (M / ‖h z‖) high
  have hd : DiffContOnCl ℂ (fun w => (p w)^n * h w) U :=
    ⟨(hp.pow n).differentiableOn.mul hh.differentiableOn,
     (hp.pow n).continuous.continuousOn.mul hh.continuousOn⟩
  have bound : ∀ w ∈ frontier U, ‖(p w)^n * h w‖ ≤ M := by
    intro w hw
    rw [norm_mul,norm_pow]
    rcases bd w hw with he | le
    · rw [he,norm_zero,mul_zero]
      exact (norm_nonneg _).trans (bm w hw.1)
    · exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) le)).trans
        (bm w hw.1)
  have le := Complex.norm_le_of_forall_mem_frontier_norm_le bu hd bound (subset_closure hz)
  change ‖(p z)^n * h z‖ ≤ M at le
  rw [norm_mul,norm_pow] at le
  exact (not_le_of_gt ((div_lt_iff₀ (norm_pos_iff.mpr hn)).mp gt)) le

/-- A holomorphic injection defined near an open arc on the disk side cannot
have a common limit throughout that arc. A small cap about a point a of
the arc is cut out by ‖z + a‖ > q, with q just below two. -/
theorem no_constant_arc (S : Set ℂ) (g : ℂ → ℂ) (c : ℂ)
    (diff : DifferentiableOn ℂ g S) (inj : Set.InjOn g S) :
    interior {z : ↥(sphere (0 : ℂ) 1) | S ∈ 𝓝[ball 0 1] (z : ℂ) ∧
      Tendsto g (𝓝[ball 0 1] (z : ℂ)) (𝓝 c)} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro a ha
  let D := ball (0 : ℂ) 1
  have an : ‖(a : ℂ)‖ = 1 := by simp
  obtain ⟨b,bp,arc⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  obtain ⟨d,dp,dom⟩ := Metric.mem_nhdsWithin_iff.mp (interior_subset ha).1
  let r := min b d
  have rp : 0 < r := lt_min bp dp
  obtain ⟨k,lo,hi⟩ := exists_between
    (show max 0 (4 - r^2) < (4 : ℝ) from max_lt (by norm_num) (by nlinarith))
  let q := Real.sqrt k
  have qp : 0 < q := Real.sqrt_pos.2 (lt_of_le_of_lt (le_max_left _ _) lo)
  have qs : q^2 = k := Real.sq_sqrt (le_of_lt (lt_of_le_of_lt (le_max_left _ _) lo))
  have q2 : q < 2 := by nlinarith
  let V := {w : ℂ | q < ‖w + (a : ℂ)‖}
  let U := D ∩ V
  have vo : IsOpen V := isOpen_lt continuous_const (continuous_id.add continuous_const).norm
  have uo : IsOpen U := isOpen_ball.inter vo
  have av : (a : ℂ) ∈ V := by
    change q < ‖(a : ℂ) + (a : ℂ)‖
    rw [← two_mul, norm_mul, an, mul_one]
    simpa using q2
  have ac : (a : ℂ) ∈ closure U := by
    have ad : (a : ℂ) ∈ closure D := by
      rw [show D = ball (0 : ℂ) 1 from rfl,closure_ball 0 one_ne_zero]
      exact sphere_subset_closedBall a.property
    apply _root_.mem_closure_iff.mpr
    intro O ho ao
    obtain ⟨w,⟨wo,wv⟩,wd⟩ := mem_closure_iff.mp ad _ (ho.inter vo) ⟨ao,av⟩
    exact ⟨w,wo,wd,wv⟩
  have disk : closure U ⊆ closedBall (0 : ℂ) 1 :=
    (closure_mono (show U ⊆ D from inter_subset_left)).trans closure_ball_subset_closedBall
  have close (w : ℂ) (hw : w ∈ closure U) : dist w (a : ℂ) < r := by
    have wn : ‖w‖ ≤ 1 := by simpa using mem_closedBall.mp (disk hw)
    have pw : q ≤ ‖w + (a : ℂ)‖ := by
      apply closure_minimal (s := U) (t := {v : ℂ | q ≤ ‖v + (a : ℂ)‖})
        (fun v hv => (show q < ‖v + (a : ℂ)‖ from hv.2).le)
        (isClosed_le continuous_const (continuous_id.add continuous_const).norm) hw
    have pl := parallelogram_law_with_norm ℂ w (a : ℂ)
    rw [dist_eq_norm]
    have kl := (max_lt_iff.mp lo).2
    nlinarith [norm_nonneg w, sq_le_sq₀ qp.le (norm_nonneg (w + (a : ℂ))) |>.mpr pw]
  have inside (w : ℂ) (hw : w ∈ closure U) (wd : w ∈ D) : w ∈ S :=
    dom ⟨(close w hw).trans_le (min_le_right _ _),wd⟩
  have edge (w : ℂ) (hw : w ∈ closure U) (wd : w ∉ D) :
      Tendsto g (𝓝[U] w) (𝓝 c) := by
    have ws : w ∈ sphere (0 : ℂ) 1 := mem_sphere.mpr
      (le_antisymm (mem_closedBall.mp (disk hw)) (le_of_not_gt wd))
    have near : (⟨w,ws⟩ : ↥(sphere (0 : ℂ) 1)) ∈ ball a b :=
      mem_ball.mpr ((close w hw).trans_le (min_le_left _ _))
    exact (arc near).2.mono_left (nhdsWithin_mono w inter_subset_left)
  have sub : U ⊆ S := fun w hw => inside w (subset_closure hw) hw.1
  let F := extendFrom U g
  have con : ContinuousOn F (closure U) := by
    apply continuousOn_extendFrom (Subset.refl _)
    intro w hw
    by_cases wd : w ∈ D
    · exact ⟨g w,(diff.continuousOn w (inside w hw wd)).mono sub⟩
    · exact ⟨c,edge w hw wd⟩
  have agrees : EqOn F g U := extendFrom_extends (diff.continuousOn.mono sub)
  have hf : DiffContOnCl ℂ F U := ⟨(diff.mono sub).congr agrees,con⟩
  let p := fun w : ℂ => (w + (a : ℂ)) / (q : ℂ)
  have pd : Differentiable ℂ p := by unfold p; fun_prop
  have more (w : ℂ) : 1 < ‖p w‖ ↔ w ∈ V := by
    simp only [p,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos qp,one_lt_div qp]
    rfl
  have bound (w : ℂ) (hw : w ∈ frontier U) : F w - c = 0 ∨ ‖p w‖ ≤ 1 := by
    by_cases wd : w ∈ D
    · right
      apply le_of_not_gt
      intro gt
      exact hw.2 (uo.interior_eq.symm ▸ (show w ∈ U from ⟨wd,(more w).mp gt⟩))
    · left
      exact sub_eq_zero.mpr (extendFrom_eq hw.1 (edge w hw.1 wd))
  have constant (w : ℂ) (hw : w ∈ U) : g w = c := by
    rw [← agrees hw]
    exact sub_eq_zero.mp (peak_zero (isBounded_ball.subset (show U ⊆ D from inter_subset_left))
      (hf.sub_const c) pd bound hw ((more w).mpr hw.2))
  have ss : U.Subsingleton := fun w hw v hv =>
    inj (sub hw) (sub hv) ((constant w hw).trans (constant v hv).symm)
  rw [ss.closure_eq] at ac
  exact (ne_of_lt (mem_ball.mp ac.1)) (mem_sphere.mp a.property)


section Fiber

variable {P Y Z : Type*} [TopologicalSpace P] [TopologicalSpace Y] [TopologicalSpace Z]
  [T2Space Y] {S : Set P} {p : P → Y} {q : P → Z}

/-- Compactness turns containment of a whole fiber in an open set into
a uniform neighborhood on the base. -/
theorem shrink (hc : IsCompact (closure S)) (hp : Continuous p) (hq : Continuous q)
    {y : Y} {V : Set Z} (hv : IsOpen V)
    (sub : q '' (closure S ∩ p ⁻¹' {y}) ⊆ V) :
    ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ q '' (S ∩ p ⁻¹' W) ⊆ V := by
  let K := closure S ∩ q ⁻¹' Vᶜ
  have hk : IsCompact K := hc.inter_right (hv.isClosed_compl.preimage hq)
  refine ⟨(p '' K)ᶜ, (hk.image hp).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨u,⟨hu,hv'⟩,e⟩
    exact hv' (sub ⟨u,⟨hu,e⟩,rfl⟩)
  · rintro _ ⟨u,⟨hu,hw⟩,rfl⟩
    by_contra hn
    exact hw ⟨u,⟨subset_closure hu,hn⟩,rfl⟩

/-- A connected interior approach at arbitrarily small scales suffices.
The target need not be metrizable. -/
theorem fiber_preconnected [T2Space Z] [NormalSpace Z] (hc : IsCompact (closure S))
    (hp : Continuous p) (hq : Continuous q) (y : Y)
    (basis : ∀ W : Set Y, IsOpen W → y ∈ W →
      ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ V ⊆ W ∧ IsPreconnected (q '' (S ∩ p ⁻¹' V))) :
    IsPreconnected (q '' (closure S ∩ p ⁻¹' {y})) := by
  have cl : IsClosed (q '' (closure S ∩ p ⁻¹' {y})) :=
    ((hc.inter_right (isClosed_singleton.preimage hp)).image hq).isClosed
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed cl).mpr
  intro C D hC hD cover disj
  obtain ⟨U,V,hu,hv,cu,dv,sep⟩ := normal_separation hC hD disj
  obtain ⟨W,hw,yw,sub⟩ := shrink hc hp hq (y := y) (hu.union hv)
    (cover.trans (union_subset_union cu dv))
  obtain ⟨L,hl,yl,lw,con⟩ := basis W hw yw
  have incl : q '' (S ∩ p ⁻¹' L) ⊆ U ∪ V :=
    (image_mono (inter_subset_inter (Subset.refl S) (preimage_mono lw))).trans sub
  have meets (O : Set Z) (ho : IsOpen O) {z : Z}
      (hz : z ∈ q '' (closure S ∩ p ⁻¹' {y})) (zo : z ∈ O) :
      ((q '' (S ∩ p ⁻¹' L)) ∩ O).Nonempty := by
    obtain ⟨u,⟨hu',he⟩,rfl⟩ := hz
    obtain ⟨v,⟨vl,vo⟩,vs⟩ := mem_closure_iff.mp hu' _
      ((hl.preimage hp).inter (ho.preimage hq)) ⟨show p u ∈ L by rwa [show p u = y from he], zo⟩
    exact ⟨q v,⟨v,⟨vs,vl⟩,rfl⟩,vo⟩
  by_cases h : q '' (closure S ∩ p ⁻¹' {y}) ⊆ C
  · exact Or.inl h
  right
  obtain ⟨x,hx,hx'⟩ := not_subset.mp h
  intro z hz
  by_contra hn
  obtain ⟨_,_,hu',hv'⟩ := con U V hu hv incl (meets U hu hz (cu ((cover hz).resolve_right hn)))
    (meets V hv hx (dv ((cover hx).resolve_left hx')))
  exact disjoint_left.mp sep hu' hv'

end Fiber

/-- Stereographic projection exhibits an open subarc of every
nontrivial connected subset of the circle. -/
theorem circle_thin (K : Set ↥(sphere (0 : ℂ) 1))
    (hc : IsPreconnected K) (ht : interior K = ∅) : K.Subsingleton := by
  classical
  intro a ha b hb
  have missing : ∃ v, v ∉ K := by
    by_contra! allK
    have eq : K = univ := eq_univ_of_forall allK
    rw [eq, interior_univ] at ht
    exact (show a ∈ (∅ : Set ↥(sphere (0 : ℂ) 1)) from ht ▸ mem_univ a)
  obtain ⟨v,hv⟩ := missing
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  let r : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let e := (stereographic' 1 v).transHomeomorph r.toHomeomorph
  have sub : K ⊆ e.source := by
    change K ⊆ (stereographic' 1 v).source
    rw [stereographic'_source]
    exact fun x hx he => hv ((show x = v from he) ▸ hx)
  have image := hc.image e (e.continuousOn.mono sub)
  have no_lt {x y} (hx : x ∈ K) (hy : y ∈ K) (lt : e x < e y) : False := by
    have ii : Ioo (e x) (e y) ⊆ e '' K :=
      Ioo_subset_Icc_self.trans (image.Icc_subset (mem_image_of_mem e hx) (mem_image_of_mem e hy))
    have pull : e.source ∩ e ⁻¹' Ioo (e x) (e y) ⊆ K := by
      rintro w ⟨hw,hw'⟩
      obtain ⟨t,ht',he⟩ := ii hw'
      exact (e.injOn (sub ht') hw he) ▸ ht'
    obtain ⟨w,hw⟩ := nonempty_Ioo.mpr lt
    obtain ⟨t,ht',he⟩ := ii hw
    have ti := interior_maximal pull (e.isOpen_inter_preimage isOpen_Ioo)
      (show t ∈ e.source ∩ e ⁻¹' Ioo (e x) (e y) from ⟨sub ht', by change e t ∈ Ioo (e x) (e y); rwa [he]⟩)
    rw [ht] at ti
    exact ti
  exact e.injOn (sub ha) (sub hb) (le_antisymm (le_of_not_gt (no_lt hb ha))
    (le_of_not_gt (no_lt ha hb)))


section Disk

variable {X : Type} [TopologicalSpace X]
  {G : Set X} {f : OpenPartialHomeomorph ℂ X} {z : ℂ} {x : X}

/-- Every sufficiently small crosscut meets a prescribed neighborhood
of a cluster point admitting a connected approach from within G. -/
theorem hits_crosscuts (hs : f.source = ball 0 1) (ht : f.target = G)
    (hz : z ∈ sphere (0 : ℂ) 1)
    (h : (z, x) ∈ closure ((fun w : ℂ => (w, f w)) '' ball 0 1))
    {U V : Set X} (hv : IsOpen V) (xv : x ∈ V) (vu : V ⊆ U)
    (con : IsPreconnected (G ∩ V)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      ¬ Disjoint (f '' (ball 0 1 ∩ sphere z r)) U := by
  have near (r : ℝ) (hr : 0 < r) :
      ∃ w ∈ ball (0 : ℂ) 1, f w ∈ V ∧ dist w z < r := by
    obtain ⟨_,⟨hw,hv'⟩,w,hw',rfl⟩ := mem_closure_iff.mp h
      (ball z r ×ˢ V) (isOpen_ball.prod hv) ⟨mem_ball_self hr,xv⟩
    exact ⟨w,hw',hv',hw⟩
  obtain ⟨a,ha,av,_⟩ := near 1 one_pos
  have ne : a ≠ z := by
    rintro rfl
    exact (lt_irrefl (dist a 0)) ((mem_ball.mp ha).trans_eq (mem_sphere.mp hz).symm)
  refine ⟨dist a z,dist_pos.mpr ne,?_⟩
  intro r hr hr' hd
  obtain ⟨b,hb,bv,br⟩ := near r hr
  have ci : IsPreconnected (f.symm '' (G ∩ V)) :=
    con.image _ (f.continuousOn_symm.mono (by rw [ht]; exact inter_subset_left))
  have inside (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) (wv : f w ∈ V) :
      w ∈ f.symm '' (G ∩ V) :=
    ⟨f w,⟨ht ▸ f.map_source (hs ▸ hw),wv⟩,f.left_inv (hs ▸ hw)⟩
  have cd := ci.image (fun w => dist w z) (continuous_id.dist continuous_const).continuousOn
  obtain ⟨w,⟨u,⟨ug,uv⟩,rfl⟩,e⟩ := cd.Icc_subset
    (mem_image_of_mem _ (inside b hb bv)) (mem_image_of_mem _ (inside a ha av)) ⟨br.le,hr'.le⟩
  exact disjoint_left.mp hd
    (show u ∈ f '' (ball 0 1 ∩ sphere z r) from
      ⟨f.symm u,⟨hs ▸ f.map_target (ht ▸ ug),e⟩,f.right_inv (ht ▸ ug)⟩) (vu uv)

/-- A unique cluster value is a limit because the graph closure is compact. -/
theorem unique_limit (hc : IsCompact (closure ((fun w : ℂ => (w, f w)) '' ball 0 1)))
    (hu : ∀ y : X, (z, y) ∈ closure ((fun w : ℂ => (w, f w)) '' ball 0 1) → y = x) :
    Tendsto f (𝓝[ball 0 1] z) (𝓝 x) := by
  intro V hv
  obtain ⟨V',vsub,vo,xv⟩ := mem_nhds_iff.mp hv
  have incl : Prod.snd '' (closure ((fun w : ℂ => (w, f w)) '' ball 0 1) ∩
      Prod.fst ⁻¹' {z}) ⊆ V' := by
    rintro _ ⟨⟨a,b⟩,⟨h,e⟩,rfl⟩
    change a = z at e
    subst a
    change b ∈ V'
    rwa [hu b h]
  obtain ⟨W,wo,zw,sub⟩ := shrink hc continuous_fst continuous_snd vo incl
  change f ⁻¹' V ∈ 𝓝[ball 0 1] z
  refine Filter.mem_of_superset (inter_mem
    (mem_nhdsWithin_of_mem_nhds (wo.mem_nhds zw)) self_mem_nhdsWithin) ?_
  intro a ha
  exact vsub (sub ⟨(a,f a),⟨⟨a,ha.2,rfl⟩,ha.1⟩,rfl⟩)

end Disk

/-- An ambient preconnected set contained in the circle is thin
in the relative topology only if it is a subsingleton. -/
theorem disk_thin {F : Set ℂ} (sub : F ⊆ sphere 0 1) (con : IsPreconnected F)
    (thin : interior {z : ↥(sphere (0 : ℂ) 1) | (z : ℂ) ∈ F} = ∅) : F.Subsingleton := by
  let K := {z : ↥(sphere (0 : ℂ) 1) | (z : ℂ) ∈ F}
  have lift : IsPreconnected K := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    have he : Subtype.val '' K = F := by
      ext x
      constructor
      · rintro ⟨z,h,rfl⟩
        exact h
      · intro hx
        exact ⟨⟨x,sub hx⟩,hx,rfl⟩
    rwa [he]
  intro x hx y hy
  exact congrArg Subtype.val (circle_thin K lift thin
    (show (⟨x, sub hx⟩ : ↥(sphere (0 : ℂ) 1)) ∈ K from hx)
    (show (⟨y, sub hy⟩ : ↥(sphere (0 : ℂ) 1)) ∈ K from hy))

-- The interior graph-limit argument and compactness calculation below
-- are adapted from the parent reduction by @bigdegenenergy.
private theorem eq_at_graph_limit {P A B : Type*} [TopologicalSpace P] [TopologicalSpace A]
    [TopologicalSpace B] [T2Space B] {S : Set P} {U : Set A} {u : P → A} {v : P → B}
    {g : A → B} {p : P} (hp : p ∈ closure S) (hu : Continuous u) (hv : Continuous v)
    (hU : MapsTo u S U) (hg : ContinuousOn g U) (h : EqOn (g ∘ u) v S)
    (hpu : u p ∈ U) : g (u p) = v p := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hgu := (hg (u p) hpu).comp hu.continuousWithinAt hU
  have he : (g ∘ u) =ᶠ[𝓝[S] p] v := mem_of_superset self_mem_nhdsWithin h
  exact tendsto_nhds_unique hgu ((tendsto_congr' he).mpr (hv.continuousWithinAt))

/-- Crosscuts force the forward cluster set to be a singleton whenever nonempty.
The reverse cluster set is then connected, and a nontrivial arc in it would
contradict uniqueness in a holomorphic coordinate. -/
theorem main : H1 → H2 → OMA.R_mo_350793_R1.H2 := by
  intro h1 h2 X _ _ _ G hG hj f hs ht A atlas nr
  have localG := h1 X G hG hj f hs ht A atlas nr
  have small := h2 X G hG hj f hs ht A atlas nr
  classical
  let S := (fun z : ℂ => (z, f z)) '' ball 0 1
  let R := closure S
  have hcl : closure (ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  have hfst : Prod.fst '' S = ball (0 : ℂ) 1 := by
    rw [image_image]
    exact image_id _
  have hsnd : Prod.snd '' S = G := by
    rw [image_image]
    change f '' ball 0 1 = G
    rw [← hs, f.image_source_eq_target, ht]
  have hc : IsCompact R := by
    apply ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_univ (X := X))).of_isClosed_subset
      isClosed_closure
    refine closure_minimal ?_ (isClosed_closedBall.prod isClosed_univ)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨ball_subset_closedBall hz, mem_univ _⟩
  have hfst' : Prod.fst '' R = closedBall (0 : ℂ) 1 := by
    rw [image_closure_of_isCompact hc continuous_fst.continuousOn, hfst, hcl]
  have hsnd' : Prod.snd '' R = closure G := by
    rw [image_closure_of_isCompact hc continuous_snd.continuousOn, hsnd]
  have fwd : ∀ z ∈ sphere (0 : ℂ) 1, ∀ x : X, (z,x) ∈ R → x ∈ frontier G := by
    intro z hz x h
    rw [frontier,hG.interior_eq]
    refine ⟨hsnd' ▸ mem_image_of_mem Prod.snd h,?_⟩
    intro hx
    have he : f.symm x = z := by
      apply eq_at_graph_limit h continuous_snd continuous_fst (U := f.target)
        (g := f.symm) ?_ f.continuousOn_symm ?_ (ht ▸ hx)
      · rintro _ ⟨w,hw,rfl⟩
        exact f.map_source (hs ▸ hw)
      · rintro _ ⟨w,hw,rfl⟩
        exact f.left_inv (hs ▸ hw)
    have hb : f.symm x ∈ ball (0 : ℂ) 1 := hs ▸ f.map_target (ht ▸ hx)
    rw [he] at hb
    exact (ne_of_lt (mem_ball.mp hb)) (mem_sphere.mp hz)
  have rev : ∀ x ∈ frontier G, ∀ z : ℂ, (z,x) ∈ R → z ∈ sphere (0 : ℂ) 1 := by
    intro x hx z h
    rw [← frontier_ball 0 one_ne_zero,frontier,isOpen_ball.interior_eq,hcl]
    refine ⟨hfst' ▸ mem_image_of_mem Prod.fst h,?_⟩
    intro hz
    have he : f z = x := by
      apply eq_at_graph_limit h continuous_fst continuous_snd (U := f.source)
        (g := f) ?_ f.continuousOn ?_ (hs ▸ hz)
      · rintro _ ⟨w,hw,rfl⟩
        exact hs ▸ hw
      · rintro _ ⟨w,hw,rfl⟩
        rfl
    rw [frontier,hG.interior_eq] at hx
    apply hx.2
    rw [← he, ← ht]
    exact f.map_source (hs ▸ hz)
  have single : ∀ z ∈ sphere (0 : ℂ) 1, ∀ x y : X, (z,x) ∈ R → (z,y) ∈ R → x = y := by
    intro z hz x y hx hy
    by_contra ne
    have bx := fwd z hz x hx
    have by' := fwd z hz y hy
    obtain ⟨U,V,uo,xu,vo,yv,cuts⟩ := small z hz x bx y by' ne
    obtain ⟨_,ho,hw,hu,con⟩ := localG x bx U uo xu
    obtain ⟨a,ap,hu'⟩ := hits_crosscuts hs ht hz hx ho hw hu con
    obtain ⟨_,ho,hw,hv,con⟩ := localG y by' V vo yv
    obtain ⟨b,bp,hv'⟩ := hits_crosscuts hs ht hz hy ho hw hv con
    obtain ⟨r,rp,lt,miss⟩ := cuts (min a b) (lt_min ap bp)
    exact miss.elim (hu' r rp (lt_min_iff.mp lt).1) (hv' r rp (lt_min_iff.mp lt).2)
  refine ⟨single,?_⟩
  intro x hx
  let F := {z : ℂ | (z,x) ∈ R}
  have sub : F ⊆ sphere 0 1 := fun z h => rev x hx z h
  have con : IsPreconnected F := by
    have eq : F = Prod.fst '' (R ∩ Prod.snd ⁻¹' {x}) := by
      ext z
      constructor
      · intro h
        exact ⟨(z,x),⟨h,rfl⟩,rfl⟩
      · rintro ⟨⟨a,b⟩,⟨h,e⟩,rfl⟩
        change b = x at e
        subst b
        exact h
    rw [eq]
    apply fiber_preconnected hc continuous_snd continuous_fst x
    intro W wo xw
    obtain ⟨V,vo,xv,vw,vc⟩ := localG x hx W wo xw
    refine ⟨V,vo,xv,vw,?_⟩
    have e : Prod.fst '' (S ∩ Prod.snd ⁻¹' V) = f.symm '' (G ∩ V) := by
      ext w
      constructor
      · rintro ⟨_,⟨⟨t,ht',rfl⟩,hv⟩,rfl⟩
        exact ⟨f t,⟨ht ▸ f.map_source (hs ▸ ht'),hv⟩,f.left_inv (hs ▸ ht')⟩
      · rintro ⟨u,⟨ug,uv⟩,rfl⟩
        refine ⟨(f.symm u,u),⟨⟨f.symm u,hs ▸ f.map_target (ht ▸ ug),?_⟩,uv⟩,rfl⟩
        exact Prod.ext rfl (f.right_inv (ht ▸ ug))
    rw [e]
    exact vc.image _ (f.continuousOn_symm.mono (by rw [ht]; exact inter_subset_left))
  have thin : interior {z : ↥(sphere (0 : ℂ) 1) | (z : ℂ) ∈ F} = ∅ := by
    obtain ⟨e,_,xe,diff⟩ := atlas x
    let D := f.source ∩ f ⁻¹' e.target
    have inj : InjOn (e.symm ∘ f) D :=
      fun _ ha _ hb he => f.injOn ha.1 hb.1 (e.symm.injOn ha.2 hb.2 he)
    have emp := no_constant_arc D (e.symm ∘ f) (e.symm x) diff inj
    apply Set.eq_empty_of_subset_empty
    refine (interior_mono ?_).trans_eq emp
    intro z hz
    have lim : Tendsto f (𝓝[ball 0 1] (z : ℂ)) (𝓝 x) :=
      unique_limit hc (fun y hy => single z z.property y x hy hz)
    exact ⟨inter_mem (by rw [hs]; exact self_mem_nhdsWithin)
      (lim (e.open_target.mem_nhds xe)), (e.symm.continuousAt xe).tendsto.comp lim⟩
  intro z w hz hw
  exact disk_thin sub con thin hz hw

end OMA.R_mo_350793_R1_H2_R1
