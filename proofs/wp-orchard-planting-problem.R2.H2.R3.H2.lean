import OMAReductions.R_wp_orchard_planting_problem_R2_H2_R3

/-!
Credit: @ihor-sokoliuk. A shear (u,v) ↦ (u+tv,v) separates all points
in the first coordinate outside a finite set of parameters. In these
coordinates collinearity is a single cross multiplication for each point.
-/

namespace OMA.OrchardShear

open OMA.S_wp_orchard_planting_problem Finset

lemma separating (P : Finset Plane) :
    ∃ t : ℝ, Set.InjOn (fun a : Plane => a 0 + t*a 1) (P : Set Plane) := by
  classical
  let bad := fun z : Plane × Plane => (z.2 0 - z.1 0) / (z.1 1 - z.2 1)
  obtain ⟨t, avoid⟩ := Infinite.exists_notMem_finset ((P ×ˢ P).image bad)
  refine ⟨t, ?_⟩
  intro a ha b hb h
  change a 0 + t*a 1 = b 0 + t*b 1 at h
  by_cases same : a 1 = b 1
  · have first : a 0 = b 0 := by rw [same] at h; linarith
    ext i
    fin_cases i
    · exact first
    · exact same
  · exfalso
    apply avoid
    refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, ?_⟩
    exact (div_eq_iff (sub_ne_zero.mpr same)).mpr (by linarith)

lemma cross (t : ℝ) (a b : Plane) (S : Set Plane) (ha : a ∈ S) (hb : b ∈ S)
    (diff : a 0 + t*a 1 ≠ b 0 + t*b 1) :
    let x := fun c : Plane => c 0 + t*c 1
    Collinear ℝ S ↔ ∀ u ∈ S,
      (u 1-a 1)*(x b-x a) = (b 1-a 1)*(x u-x a) := by
  intro x
  rw [collinear_iff_of_mem ha]
  constructor
  · rintro ⟨v, through⟩ u hu
    obtain ⟨r, er⟩ := through b hb
    obtain ⟨s, es⟩ := through u hu
    rw [er, es]
    simp only [x, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro all
    refine ⟨b-a, ?_⟩
    intro u hu
    let r := (x u - x a)/(x b - x a)
    have nz : x b - x a ≠ 0 := sub_ne_zero.mpr (Ne.symm diff)
    have hx : r*(x b - x a) = x u - x a := div_mul_cancel₀ _ nz
    have hy : r*(b 1-a 1) = u 1-a 1 := by
      apply mul_right_cancel₀ nz
      rw [all u hu, mul_comm r, mul_assoc, hx]
    refine ⟨r, ?_⟩
    ext i
    fin_cases i
    · change u 0 = r*(b 0 - a 0) + a 0
      unfold x at hx
      linear_combination t*hy - hx
    · change u 1 = r*(b 1 - a 1) + a 1
      linarith

end OMA.OrchardShear

theorem OMA.solution : OMA.R_wp_orchard_planting_problem_R2_H2_R3.H2 := by
  intro P
  obtain ⟨t, inj⟩ := OMA.OrchardShear.separating P
  refine ⟨t, inj, ?_⟩
  intro a ha b hb ne S aS bS
  exact OMA.OrchardShear.cross t a b S aS bS (fun e => ne (inj ha hb e))
