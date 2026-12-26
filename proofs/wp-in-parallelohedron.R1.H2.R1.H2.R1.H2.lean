import OMAReductions.R_wp_in_parallelohedron_R1_H2_R1_H2_R1

/-! # Short lattice vectors and the reverse inclusion at the boundary

The norm-to-half-space conversion and convexity proofs below are from @gdyan2022, PR 181137,
`wp-in-parallelohedron.R1`. The immediate parent is @dzako's PR 268478.
Covering, strict radial contraction and finite truncation give the exact
certificate for any generating set.
-/
namespace FiniteVoronoiTest
open OMA.S_wp_in_parallelohedron

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)


private lemma half {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ ‖x - v‖ ↔ 2 * inner ℝ x v ≤ ‖v‖ ^ 2 := by
  have hsq : ‖x‖ ≤ ‖x - v‖ ↔ ‖x‖ ^ 2 ≤ ‖x - v‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg x) (norm_nonneg (x - v))).symm
  rw [hsq, norm_sub_sq_real]
  constructor <;> intro h <;> linarith

private lemma convexCell {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (voronoiCell b) := by
  intro x hx y hy a c ha hc hac v hv
  rw [half]
  have hx' := (half x v).mp (hx v hv)
  have hy' := (half y v).mp (hy v hv)
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  calc 2 * (a * inner ℝ x v + c * inner ℝ y v)
      = a * (2 * inner ℝ x v) + c * (2 * inner ℝ y v) := by ring
    _ ≤ a * ‖v‖ ^ 2 + c * ‖v‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hc)
    _ = (a + c) * ‖v‖ ^ 2 := by ring
    _ = ‖v‖ ^ 2 := by rw [hac, one_mul]



private lemma shorter {d : ℕ} (b : Module.Basis (Fin d) ℝ (E d))
    {x : E d} (hx : x ∈ voronoiCell b) {t : ℝ} (ht : 0≤t) (lt : t<1)
    {v : E d} (hv : v ∈ lattice b) (nz : v ≠ 0) : ‖t • x‖ < ‖t • x-v‖ := by
  have orig := (half x v).mp (hx v hv)
  have positive : 0<‖v‖^2 := pow_pos (norm_pos_iff.mpr nz) _
  have strict : 2*inner ℝ (t • x) v < ‖v‖^2 := calc
    _ = t*(2*inner ℝ x v) := by rw [real_inner_smul_left];ring
    _ ≤ t*‖v‖^2 := mul_le_mul_of_nonneg_left orig ht
    _ < 1*‖v‖^2 := mul_lt_mul_of_pos_right lt positive
    _ = _ := one_mul _
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real]
  linarith

/-- Any closed subset of the Voronoi cell that covers by translates of the
same lattice equals the cell, without any interior-disjointness assumption. -/
theorem closedCover {d : ℕ} (b : Module.Basis (Fin d) ℝ (E d)) {C : Set (E d)}
    (closed : IsClosed C) (inside : C ⊆ voronoiCell b)
    (cover : ∀ x, ∃ v ∈ lattice b, x-v ∈ C) : C=voronoiCell b := by
  refine Set.Subset.antisymm inside ?_
  intro x hx
  let B : Set ℝ := (fun t : ℝ => t • x) ⁻¹' C
  have closedB : IsClosed B := closed.preimage (continuous_id.smul continuous_const)
  have prior : Set.Ico (0:ℝ) 1 ⊆ B := by
    intro t ht
    obtain ⟨v,hv,mem⟩ := cover (t • x)
    by_cases z : v=0
    · simpa [B,z] using mem
    · have nv : -v ∈ lattice b := (Submodule.span ℤ (Set.range b)).neg_mem hv
      have le := (inside mem) (-v) nv
      have reverse : ‖t • x-v‖ ≤ ‖t • x‖ := by simpa only [sub_neg_eq_add,sub_add_cancel] using le
      exact False.elim ((not_lt_of_ge reverse) (shorter b hx ht.1 ht.2 hv z))
  have edge : (1:ℝ) ∈ closure (Set.Ico (0:ℝ) 1) := by
    rw [closure_Ico (by norm_num : (0:ℝ) ≠ 1)]
    exact ⟨by norm_num,le_rfl⟩
  have one := closure_minimal prior closedB edge
  simpa [B] using one


/-- If there is any violated short-vector inequality, choose one of minimum
norm. A nonnegative-inner-product splitting would yield a shorter violation. -/
private theorem prune {d : ℕ} (b : Module.Basis (Fin d) ℝ (E d)) (x : E d) (r : ℝ)
    (shortFinite : ({v ∈ lattice b | v ≠ 0 ∧ ‖v‖ ≤ r}).Finite)
    (tests : ∀ v ∈ lattice b, v ≠ 0 → ‖v‖ ≤ r →
      (∀ u ∈ lattice b, ∀ w ∈ lattice b, u ≠ 0 → w ≠ 0 →
       v=u+w → inner ℝ u w < 0) → 2*inner ℝ x v ≤ ‖v‖^2) :
    ∀ v ∈ lattice b, v ≠ 0 → ‖v‖ ≤ r → 2*inner ℝ x v ≤ ‖v‖^2 := by
  let bad : Set (E d) := {v | v ∈ lattice b ∧ v ≠ 0 ∧ ‖v‖ ≤ r ∧ ‖v‖^2 < 2*inner ℝ x v}
  have fin : bad.Finite := shortFinite.subset fun v hv => ⟨hv.1,hv.2.1,hv.2.2.1⟩
  intro v hv nz le
  by_contra! fail
  obtain ⟨m,hm,minimal⟩ := Set.exists_min_image bad (fun z => ‖z‖) fin
    ⟨v,hv,nz,le,fail⟩
  obtain ⟨lat,nonzero,small,viol⟩ := hm
  apply (not_le_of_gt viol) (tests m lat nonzero small ?_)
  intro u hu w hw nu nw split
  by_contra! pos
  have sq : ‖m‖^2=‖u‖^2+2*inner ℝ u w+‖w‖^2 := split ▸ norm_add_sq_real u w
  have hnu : 0<‖u‖^2 := pow_pos (norm_pos_iff.mpr nu) _
  have hnw : 0<‖w‖^2 := pow_pos (norm_pos_iff.mpr nw) _
  have lu : ‖u‖<‖m‖ := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have lw : ‖w‖<‖m‖ := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have good {y : E d} (hy : y ∈ lattice b) (ny : y≠0) (ly : ‖y‖<‖m‖) :
      2*inner ℝ x y ≤ ‖y‖^2 := by
    by_contra! vio
    exact (not_le_of_gt ly) (minimal y ⟨hy,ny,ly.le.trans small,vio⟩)
  have gu := good hu nu lu
  have gw := good hw nw lw
  rw [split,inner_add_right] at viol
  rw [split] at sq
  linarith


private abbrev Lat {d : ℕ} (b : Module.Basis (Fin d) ℝ (E d)) := Submodule.span ℤ (Set.range b)
private abbrev Critical {d : ℕ} (b : Module.Basis (Fin d) ℝ (E d)) (v : E d) :=
  ∀ u ∈ lattice b, ∀ w ∈ lattice b, u ≠ 0 → w ≠ 0 → v=u+w → inner ℝ u w < 0

private noncomputable def parity {d : ℕ} (b : Module.Basis (Fin d) ℝ (E d)) (x : Lat b) :
    Fin d → ZMod 2 := fun i => (((b.restrictScalars ℤ).equivFun x i : ℤ) : ZMod 2)

private lemma twice_difference {d : ℕ} (b : Module.Basis (Fin d) ℝ (E d)) (x y : Lat b)
    (same : parity b x=parity b y) : ∃ u : Lat b, x-y=u+u := by
  let F := (b.restrictScalars ℤ).equivFun
  let u := F.symm (fun i => (F x i-F y i)/2)
  refine ⟨u,F.injective ?_⟩
  funext i
  rw [map_sub,map_add]
  change F x i-F y i = F u i+F u i
  have ev : F u=(fun i => (F x i-F y i)/2) := F.apply_symm_apply _
  rw [ev]
  have coord := (ZMod.intCast_eq_intCast_iff' (F x i) (F y i) 2).mp (congrFun same i)
  dsimp only
  omega

/-- A critical vector is shorter than every other vector of the same coordinate
parities, up to its antipode. -/
private lemma same_or_neg {d : ℕ} (b : Module.Basis (Fin d) ℝ (E d)) (x y : Lat b)
    (crit : Critical b x) (same : parity b x=parity b y)
    (le : ‖(y : E d)‖≤‖(x : E d)‖) : y=x ∨ y= -x := by
  obtain ⟨u,hu⟩ := twice_difference b x y same
  have relation : (x:E d)-(y:E d)=(u:E d)+(u:E d) := congrArg Subtype.val hu
  by_cases h₁ : (u:E d)=0
  · left; apply Subtype.ext
    rw [h₁,zero_add,sub_eq_zero] at relation
    exact relation.symm
  by_cases h₂ : (x:E d)-(u:E d)=0
  · right; apply Subtype.ext
    change (y:E d)= -(x:E d)
    have eq := sub_eq_zero.mp h₂
    rw [← eq] at relation
    calc
      (y:E d) = (x:E d)-((x:E d)-(y:E d)) := by abel
      _ = _ := by rw [relation]; abel
  have sum : (x:E d)=(u:E d)+((x:E d)-(u:E d)) := by abel
  have diff : (y:E d)=((x:E d)-(u:E d))-(u:E d) := by
    calc
      (y:E d) = (x:E d)-((x:E d)-(y:E d)) := by abel
      _ = _ := by rw [relation]; abel
  have neg := crit u u.prop ((x:E d)-(u:E d)) ((Lat b).sub_mem x.prop u.prop) h₁ h₂ sum
  have addEq := norm_add_sq_real (u:E d) ((x:E d)-(u:E d))
  rw [←sum] at addEq
  have subEq := norm_sub_sq_real ((x:E d)-(u:E d)) (u:E d)
  rw [←diff,real_inner_comm (u:E d) ((x:E d)-(u:E d))] at subEq
  have sqle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr le
  exfalso; linarith

/-- There is a single list of at most 2(2^d−1) oriented vectors containing
every possible critical vector of the lattice, independently of the radius. -/
theorem dimensionBound {d : ℕ} (b : Module.Basis (Fin d) ℝ (E d)) :
    ∃ W : Finset (E d), W.card ≤ 2*(2^d-1) ∧
      ∀ v ∈ lattice b, v≠0 → Critical b v → v ∈ W := by
  classical
  let C := Fin d → ZMod 2
  let colors : Finset C := Finset.univ.erase 0
  let H (a : C) := ∃ z : Lat b, Critical b z ∧ parity b z=a
  let rep (a : C) : Lat b := if hit : H a then Classical.choose hit else 0
  let pair (a : C) : Finset (E d) := {(rep a : E d), -(rep a : E d)}
  refine ⟨colors.biUnion pair,?_,?_⟩
  · have cardC : colors.card=2^d-1 := by simp [colors,C, Finset.card_erase_of_mem]
    calc
      _ ≤ ∑ a ∈ colors, (pair a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ colors, 2 := by
        apply Finset.sum_le_sum
        intro a _
        exact Finset.card_le_two
      _ = _ := by simp [cardC,Nat.mul_comm]
  · intro v hv nz crit
    let x : Lat b := ⟨v,hv⟩
    let a := parity b x
    have c0 : parity b 0=0 := by ext i;simp [parity]
    have an : a ≠ 0 := by
      intro az
      have same : parity b x=parity b 0 := az.trans c0.symm
      obtain h|h := same_or_neg b x 0 crit same (by simp)
      · exact nz (congrArg Subtype.val h.symm)
      · have z : x=0 := by simpa using congrArg Neg.neg h.symm
        exact nz (congrArg Subtype.val z)
    have hit : H a := ⟨x,crit,rfl⟩
    have picked : Critical b (rep a) ∧ parity b (rep a)=a := by
      simpa only [rep,dif_pos hit] using Classical.choose_spec hit
    have eq : x=rep a ∨ x= -(rep a) := by
      rcases le_total ‖(x:E d)‖ ‖(rep a:E d)‖ with le|le
      · exact same_or_neg b (rep a) x picked.1 picked.2 le
      · rcases same_or_neg b x (rep a) crit picked.2.symm le with h|h
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h];simp)
    apply Finset.mem_biUnion.mpr
    refine ⟨a,Finset.mem_erase.mpr ⟨an,Finset.mem_univ _⟩,?_⟩
    change (x:E d) ∈ ({(rep a:E d),-(rep a:E d)} : Finset (E d))
    rcases eq with h|h <;> rw [h] <;> simp


theorem finiteTest : OMA.R_wp_in_parallelohedron_R1_H2_R1_H2_R1.H2 := by
  refine ⟨fun _ b => dimensionBound b, ?_⟩
  intro d b V R bound cover
  have fin : ({v ∈ lattice b | v ≠ 0 ∧ ‖v‖ ≤ 2*R}).Finite := by
    apply (ZSpan.setFinite_inter b (Metric.isBounded_closedBall (x:=(0 : E d)) (r:=2*R))).subset
    rintro v ⟨hv,_,le⟩
    exact ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using le,hv⟩
  refine ⟨fin,?_⟩
  constructor
  · intro eq x hx v hv _ _ _
    have mem := subset_convexHull ℝ (V : Set (E d)) hx
    rw [eq] at mem
    exact (half x v).mp (mem v hv)
  · intro checks
    refine closedCover b (V.finite_toSet.isClosed_convexHull ℝ) ?_ cover
    refine convexHull_min ?_ (convexCell b)
    intro x hx v hv
    by_cases z : v=0
    · simp [z]
    by_cases short : ‖v‖ ≤ 2*R
    · exact (half x v).mpr (prune b x (2*R) fin (checks x hx) v hv z short)
    · have triangle : ‖v‖ ≤ ‖x‖+‖x-v‖ := calc
        _ = ‖x-(x-v)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
      have bx := bound x hx
      linarith





/-- In finite-dimensional Euclidean space a basis lattice has a nearest point,
giving the covering needed in the converse direction. -/
theorem cellCovers {d : ℕ} (b : Module.Basis (Fin d) ℝ (E d)) :
    ∀ x, ∃ v ∈ lattice b, x-v ∈ voronoiCell b := by
  intro x
  let L := Submodule.span ℤ (Set.range b)
  have closed : IsClosed (lattice b) := by
    change IsClosed (L.toAddSubgroup : Set (E d))
    exact AddSubgroup.isClosed_of_discrete
  have zero : (0 : E d) ∈ lattice b := L.zero_mem
  obtain ⟨v,hv,near⟩ := closed.exists_infDist_eq_dist ⟨0,zero⟩ x
  refine ⟨v,hv,?_⟩
  intro w hw
  have both : v+w ∈ lattice b := L.add_mem hv hw
  have le := Metric.infDist_le_dist_of_mem (x:=x) both
  rw [near,dist_eq_norm,dist_eq_norm] at le
  rwa [show x-v-w=x-(v+w) by abel]

/-- Every witness to the original parent conclusion gives the finite certificate. -/
theorem recover (parent : OMA.R_wp_in_parallelohedron_R1_H2_R1.H2) :
    OMA.R_wp_in_parallelohedron_R1_H2_R1_H2_R1.H1 := by
  classical
  intro d hd props P poly zero nonproduct
  obtain ⟨A,b,eq⟩ := parent d hd props P poly zero nonproduct
  obtain ⟨S,gen⟩ := poly.1
  let V : Finset (E d) := S.image (fun x => A x)
  have hull : A '' P=convexHull ℝ (V : Set _) := calc
    _ = A.toAffineMap '' convexHull ℝ (S : Set _) := by rw [gen];rfl
    _ = convexHull ℝ (A.toAffineMap '' (S : Set _)) := A.toAffineMap.image_convexHull _
    _ = _ := by simp [V]
  obtain ⟨R,bound⟩ := V.finite_toSet.isBounded.exists_norm_le
  refine ⟨A,b,V,R,hull,bound,?_,?_⟩
  · rw [eq]; exact cellCovers b
  · intro x hx v hv _ _ _
    have mem := subset_convexHull ℝ (V : Set (E d)) hx
    rw [← hull,eq] at mem
    exact (half x v).mp (mem v hv)

end FiniteVoronoiTest

theorem OMA.solution : OMA.R_wp_in_parallelohedron_R1_H2_R1_H2_R1.H2 := FiniteVoronoiTest.finiteTest

