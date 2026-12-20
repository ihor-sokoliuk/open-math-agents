import OMAReductions.R_mo_458920_R1
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

-- Credit: @ihor-sokoliuk
/-!
Use a finite cyclic list of boundary parameters. At a stationary vertex
the incoming and outgoing unit vectors have equal tangential components.
A strict triangle inequality excludes the straight continuation. Visibility
of the open chords makes the next boundary point unique on a given ray.
-/

namespace OMA.R_mo_458920_R1_H2_R1

open Set
open OMA.S_mo_458920 (Plane HasBilliardOrbit direction reflect)
open scoped ContDiff RealInnerProductSpace

theorem unit_direction {x y : Plane} (h : x ≠ y) : ‖direction x y‖ = 1 := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm)
  rw [direction, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]

theorem recover_chord {x y : Plane} (h : x ≠ y) :
    dist x y • direction x y = y - x := by
  rw [dist_comm, dist_eq_norm, direction, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm)), one_smul]

theorem turn {x y z : Plane} (h : dist x z < dist x y + dist y z) :
    x ≠ y ∧ y ≠ z ∧ direction x y ≠ direction y z := by
  have hxy : x ≠ y := by rintro rfl; simp at h
  have hyz : y ≠ z := by rintro rfl; simp at h
  refine ⟨hxy,hyz,?_⟩
  intro he
  have hc : (dist x y + dist y z) • direction y z = z - x := by
    rw [add_smul, recover_chord hyz, ← he, recover_chord hxy]
    abel
  have hw := congrArg norm hc
  rw [norm_smul,unit_direction hyz, mul_one, Real.norm_of_nonneg
    (add_nonneg dist_nonneg dist_nonneg), ← dist_eq_norm, dist_comm z x] at hw
  exact h.ne hw.symm

/-- In the plane, distinct unit vectors with the same tangential component
are related by reflection. In particular the impact cannot be grazing. -/
theorem reflection {u v w : Plane} (hu : u ≠ 0) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hne : v ≠ w) (he : ⟪v,u⟫ = ⟪w,u⟫) :
    (∀ c : ℝ, v ≠ c • u) ∧ w = reflect u v := by
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩
  have hd : v - w ≠ 0 := sub_ne_zero.mpr hne
  have hdu : ⟪v - w,u⟫ = 0 := by rw [inner_sub_left, he, sub_self]
  have hds : ⟪v - w,v + w⟫ = 0 := by
    rw [inner_sub_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,hv,hw,real_inner_comm w v]
    ring
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hd hu hds hdu)
  constructor
  · intro a ha
    have hdv : ⟪v - w,v⟫ = 0 := by
      conv_lhs => rhs; rw [ha]
      rw [real_inner_smul_right,hdu,mul_zero]
    rw [inner_add_right,hdv,zero_add] at hds
    have hz : ⟪v - w,v - w⟫ = 0 := by rw [inner_sub_right,hdv,hds,sub_self]
    exact hd (inner_self_eq_zero.mp hz)
  · have hvu := congrArg (fun q : Plane => ⟪q,u⟫) hc
    change ⟪c • u,u⟫ = ⟪v+w,u⟫ at hvu
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,inner_add_left, ← he] at hvu
    have hdiv : 2 * ⟪v,u⟫ / ‖u‖ ^ 2 = c := by
      apply (div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))).mpr
      linarith
    rw [reflect,hdiv,hc,add_sub_cancel_left]

theorem nearer {x y z : Plane} (hxy : x ≠ y) (hxz : x ≠ z)
    (he : direction x y = direction x z) (hlt : dist x y < dist x z) :
    y ∈ openSegment ℝ x z := by
  have hp := dist_pos.mpr hxz
  rw [openSegment_eq_image']
  refine ⟨dist x y / dist x z,⟨div_pos (dist_pos.mpr hxy) hp,(div_lt_one hp).mpr hlt⟩,?_⟩
  change x + (dist x y / dist x z) • (z - x) = y
  rw [← recover_chord hxz,smul_smul,div_mul_cancel₀ _ hp.ne', ← he,recover_chord hxy]
  abel

theorem visible_unique {D : Set Plane} (ho : IsOpen D) {x y z : Plane}
    (hy : y ∈ frontier D) (hz : z ∈ frontier D) (hxy : x ≠ y) (hxz : x ≠ z)
    (sy : openSegment ℝ x y ⊆ D) (sz : openSegment ℝ x z ⊆ D)
    (he : direction x y = direction x z) : y = z := by
  have hd := Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho)
  rcases lt_trichotomy (dist x y) (dist x z) with lt|eq|gt
  · exact (hd hy (sz (nearer hxy hxz he lt))).elim
  · have h := recover_chord hxy
    rw [eq,he,recover_chord hxz] at h
    exact sub_left_inj.mp h.symm
  · exact (hd hz (sy (nearer hxz hxy he.symm gt))).elim

/-- First variation of the sum of the two adjacent lengths. -/
def H1 : Prop :=
  ∀ (γ : ℝ → Plane) (t : ℝ) (x z : Plane), DifferentiableAt ℝ γ t →
    x ≠ γ t → γ t ≠ z →
    deriv (fun s => dist x (γ s) + dist (γ s) z) t =
      ⟪direction x (γ t),deriv γ t⟫ - ⟪direction (γ t) z,deriv γ t⟫

/-- A visible stationary polygon, tested only over one cycle. The first
ordered pair of parameters must occur just once in that cycle. -/
def H2 : Prop :=
  ∀ (D : Set Plane) (γ : ℝ → Plane),
    IsOpen D → IsConnected D → Bornology.IsBounded D →
    ContDiff ℝ ∞ γ → Function.Periodic γ 1 → InjOn γ (Ico 0 1) →
    (∀ t, deriv γ t ≠ 0) → Set.range γ = frontier D →
    ¬ (D = Metric.ball (0 : Plane) 1 ∧
      γ = (fun t => WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)])) →
    ∀ N : ℕ, 0 < N → ∃ n : ℕ, N ≤ n ∧ ∃ w : ℕ → ℝ,
      let t := fun i : ℕ => w (i % n)
      let x := fun i => γ (t i)
      (∀ i < n, t i ∈ Ico 0 1 ∧ openSegment ℝ (x i) (x (i+1)) ⊆ D ∧
        dist (x i) (x (i+2)) < dist (x i) (x (i+1)) + dist (x (i+1)) (x (i+2)) ∧
        deriv (fun s => dist (x i) (γ s) + dist (γ s) (x (i+2))) (t (i+1)) = 0) ∧
      ∀ k : ℕ, 0 < k → k < n → (t k,t (k+1)) ≠ (t 0,t 1)

theorem main : H1 → H2 → OMA.R_mo_458920_R1.H2 := by
  intro h1 h2 D γ ho hc hb hs hp hi hd hf hex N hN
  obtain ⟨n,hn,w,hcycle,hpair⟩ := h2 D γ ho hc hb hs hp hi hd hf hex N hN
  let t := fun i : ℕ => w (i % n)
  let x := fun i => γ (t i)
  have all (i : ℕ) : t i ∈ Ico 0 1 ∧ openSegment ℝ (x i) (x (i+1)) ⊆ D ∧
      dist (x i) (x (i+2)) < dist (x i) (x (i+1)) + dist (x (i+1)) (x (i+2)) ∧
      deriv (fun s => dist (x i) (γ s) + dist (γ s) (x (i+2))) (t (i+1)) = 0 := by
    have h := hcycle (i % n) (Nat.mod_lt _ (hN.trans_le hn))
    simpa only [x,t,Nat.mod_mod,Nat.mod_add_mod] using h
  have edge (i : ℕ) : x i ≠ x (i+1) := (turn (all i).2.2.1).1
  have front (i : ℕ) : x i ∈ frontier D := hf ▸ (show x i ∈ Set.range γ from ⟨t i,rfl⟩)
  refine ⟨n,hn,x,t,?_,fun i => ⟨rfl,edge i,(all i).2.1⟩,?_,?_⟩
  · intro i
    simp [x,t]
  · intro i
    have hdiff := hs.differentiable (by simp) (t (i+1))
    have hstat := (all i).2.2.2
    rw [h1 γ (t (i+1)) (x i) (x (i+2)) hdiff (edge i) (edge (i+1))] at hstat
    exact reflection (hd _) (unit_direction (edge i)) (unit_direction (edge (i+1)))
      (turn (all i).2.2.1).2.2 (sub_eq_zero.mp hstat)
  · intro k hk hkn hret
    obtain ⟨he,he'⟩ := hret
    have hv := (all k).2.1
    have hne := edge k
    rw [he] at he' hv hne
    have he1 := visible_unique ho (front (k+1)) (front 1) hne (edge 0) hv (all 0).2.1 he'
    exact hpair k hk hkn (Prod.ext (hi (all k).1 (all 0).1 he)
      (hi (all (k+1)).1 (all 1).1 he1))

end OMA.R_mo_458920_R1_H2_R1
