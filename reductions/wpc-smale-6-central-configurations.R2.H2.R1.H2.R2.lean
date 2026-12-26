import OMAReductions.R_wpc_smale_6_central_configurations_R2_H2_R1

-- Credit: @ihor-sokoliuk
/-!
# Compact polynomial projections for the Albouy–Chenciner exclusion

Refines the gauge-fixed branch of
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wpc-smale-6-central-configurations.R2.H2.R1.lean

Keep the original masses, pins and edge. Use the product sup metric on
the two coordinate arrays, distances and reciprocals. Its closed balls
about zero bound every entry. The inverse variables preclude collisions
even at the boundary of a box. No common bound on all solutions is required.
-/

namespace OMA.R_wpc_smale_6_central_configurations_R2_H2_R1_H2_R2

/-- Baire transfer for a positive scalar observable on a closed set.
The compact projections and the exact exhaustion are part of the result. -/
def H1 : Prop :=
  ∀ (E : Type) [MetricSpace E] [ProperSpace E] (o : E) (S : Set E) (f : E → ℝ),
    IsClosed S → Continuous f → (∀ z ∈ S, 0 < f z) →
    let K := fun N : ℕ => f '' (S ∩ Metric.closedBall o (N : ℝ))
    (∀ N, IsCompact (K N)) ∧ f '' S = ⋃ N, K N ∧
      ((∀ N, interior (K N) = ∅) ↔
        ∀ l r : ℝ, 0 < l → l < r → ∃ t ∈ Set.Ioo l r, t ∉ f '' S)

/-- Empty interior for each bounded polynomial system separately.
There are no divisions, strict separation constraints or complex variables
in the defining equations for S. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ x y : Fin n, x ≠ y → ∀ i j : Fin n, i ≠ j →
    ¬ (i = x ∧ j = y) → ¬ (i = y ∧ j = x) →
    let S : Set ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) := {z |
      let X := z.1
      let Y := z.2.1
      let d := z.2.2.1
      let w := z.2.2.2
      let U := fun u v => ∑ k ∈ Finset.univ.erase u,
        m k * w k u ^ 3 * (d k v ^ 2 - d k u ^ 2 - d u v ^ 2)
      X x = 0 ∧ Y x = 0 ∧ X y = 1 ∧ Y y = 0 ∧
      (∀ u v, 0 ≤ d u v) ∧
      (∀ u v, d u v ^ 2 = (X u - X v)^2 + (Y u - Y v)^2) ∧
      (∀ u v, d u v * w u v = if u = v then 0 else 1) ∧
      ∀ u v, U u v + U v u = (U x y + U y x) * d u v ^ 2}
    let f := fun z : ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) => z.2.2.1 i j
    ∀ N : ℕ, interior (f '' (S ∩ Metric.closedBall 0 (N : ℝ))) = ∅

theorem norm_sq (z w : ℂ) :
    ‖z-w‖^2 = (z.re-w.re)^2 + (z.im-w.im)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,sq,sq]

/-- The nonnegative square roots give precisely the complex distances. -/
theorem recover {n : ℕ} (X Y : Fin n → ℝ) (d w : Fin n → Fin n → ℝ)
    (pos : ∀ u v, 0 ≤ d u v)
    (sqdist : ∀ u v, d u v ^ 2 = (X u - X v)^2 + (Y u - Y v)^2)
    (recip : ∀ u v, d u v * w u v = if u = v then 0 else 1) :
    let q := fun u => Complex.mk (X u) (Y u)
    Function.Injective q ∧ ∀ u v, d u v = ‖q u - q v‖ := by
  intro q
  have eq (u v : Fin n) : d u v = ‖q u - q v‖ := by
    rw [← sq_eq_sq₀ (pos u v) (norm_nonneg _),norm_sq]
    exact sqdist u v
  refine ⟨?_,eq⟩
  intro u v h
  by_contra ne
  have bad := recip u v
  rw [if_neg ne, eq, h, sub_self, norm_zero, zero_mul] at bad
  exact zero_ne_one bad

theorem potential {n : ℕ} (m : Fin n → ℝ) (q : Fin n → ℂ) (d w : Fin n → Fin n → ℝ)
    (eq : ∀ u v, d u v = ‖q u - q v‖)
    (recip : ∀ u v, d u v * w u v = if u = v then 0 else 1) :
    let U := fun u v => ∑ k ∈ Finset.univ.erase u,
        m k * w k u ^ 3 * (d k v ^ 2 - d k u ^ 2 - d u v ^ 2)
    let V := fun u v => ∑ k ∈ Finset.univ.erase u,
        m k / ‖q k - q u‖ ^ 3 * (‖q k - q v‖ ^ 2 - ‖q k - q u‖ ^ 2 - ‖q u - q v‖ ^ 2)
    U = V := by
  intro U V
  funext u v
  refine Finset.sum_congr rfl fun k hk => ?_
  have h := recip k u
  rw [if_neg (Finset.mem_erase.mp hk).1] at h
  rw [← inv_eq_of_mul_eq_one_right h, eq, eq, eq, div_eq_mul_inv, inv_pow]

/-- Every constraint in the box is closed, including the equations on
off-diagonal reciprocals. On the diagonal only the zero distance matters. -/
theorem polynomial_closed {n : ℕ} (m : Fin n → ℝ) (x y : Fin n) :
    let S : Set ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) := {z |
      let X := z.1
      let Y := z.2.1
      let d := z.2.2.1
      let w := z.2.2.2
      let U := fun u v => ∑ k ∈ Finset.univ.erase u,
        m k * w k u ^ 3 * (d k v ^ 2 - d k u ^ 2 - d u v ^ 2)
      X x = 0 ∧ Y x = 0 ∧ X y = 1 ∧ Y y = 0 ∧
      (∀ u v, 0 ≤ d u v) ∧
      (∀ u v, d u v ^ 2 = (X u - X v)^2 + (Y u - Y v)^2) ∧
      (∀ u v, d u v * w u v = if u = v then 0 else 1) ∧
      ∀ u v, U u v + U v u = (U x y + U y x) * d u v ^ 2}
    IsClosed S := by
  intro S
  unfold S
  simp only [Set.ofPred_and,Set.ofPred_forall]
  repeat' first
    | apply IsClosed.inter
    | refine isClosed_iInter fun _ => ?_
    | exact isClosed_eq (by fun_prop) (by fun_prop)
    | exact isClosed_le (by fun_prop) (by fun_prop)

theorem ac_iff {n : ℕ} (m : Fin n → ℝ) (x y : Fin n)
    (q : Fin n → ℂ) (d w : Fin n → Fin n → ℝ)
    (eq : ∀ u v, d u v = ‖q u - q v‖)
    (recip : ∀ u v, d u v * w u v = if u = v then 0 else 1) :
    let U := fun u v => ∑ k ∈ Finset.univ.erase u,
        m k * w k u ^ 3 * (d k v ^ 2 - d k u ^ 2 - d u v ^ 2)
    let V := fun u v => ∑ k ∈ Finset.univ.erase u,
        m k / ‖q k - q u‖ ^ 3 * (‖q k - q v‖ ^ 2 - ‖q k - q u‖ ^ 2 - ‖q u - q v‖ ^ 2)
    (∀ u v, U u v + U v u = (U x y + U y x) * d u v ^ 2) ↔
      ∀ u v, V u v + V v u = (V x y + V y x) * ‖q u - q v‖ ^ 2 := by
  intro U V
  have h : U = V := potential m q d w eq recip
  rw [h]
  simp_rw [eq]

/-- Exact image of the distance coordinate. In the lift, diagonal
inverse variables can be taken zero using total inversion. -/
theorem exact_image {n : ℕ} (m : Fin n → ℝ) (x y i j : Fin n) :
    let S : Set ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) := {z |
      let X := z.1
      let Y := z.2.1
      let d := z.2.2.1
      let w := z.2.2.2
      let U := fun u v => ∑ k ∈ Finset.univ.erase u,
        m k * w k u ^ 3 * (d k v ^ 2 - d k u ^ 2 - d u v ^ 2)
      X x = 0 ∧ Y x = 0 ∧ X y = 1 ∧ Y y = 0 ∧
      (∀ u v, 0 ≤ d u v) ∧
      (∀ u v, d u v ^ 2 = (X u - X v)^2 + (Y u - Y v)^2) ∧
      (∀ u v, d u v * w u v = if u = v then 0 else 1) ∧
      ∀ u v, U u v + U v u = (U x y + U y x) * d u v ^ 2}
    let f := fun z : ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) => z.2.2.1 i j
    ∀ t, t ∈ f '' S ↔
    ∃ q : Fin n → ℂ, Function.Injective q ∧ q x = 0 ∧ q y = 1 ∧
      ‖q i - q j‖ = t ∧
      let V := fun u v => ∑ k ∈ Finset.univ.erase u,
        m k / ‖q k - q u‖ ^ 3 * (‖q k - q v‖ ^ 2 - ‖q k - q u‖ ^ 2 - ‖q u - q v‖ ^ 2)
      ∀ u v, V u v + V v u = (V x y + V y x) * ‖q u - q v‖ ^ 2 := by
  intro S f t
  constructor
  · rintro ⟨⟨X,Y,d,w⟩,h,rfl⟩
    obtain ⟨Xx,Yx,Xy,Yy,pos,sqdist,recip,ac⟩ := h
    let q := fun u => Complex.mk (X u) (Y u)
    obtain ⟨inj,eq⟩ := recover X Y d w pos sqdist recip
    refine ⟨q,inj,?_,?_,(eq i j).symm,(ac_iff m x y q d w eq recip).mp ac⟩
    · exact Complex.ext Xx Yx
    exact Complex.ext Xy Yy
  rintro ⟨q,inj,hx,hy,rfl,ac⟩
  let d := fun u v => ‖q u - q v‖
  let w := fun u v => (d u v)⁻¹
  have recip (u v : Fin n) : d u v * w u v = if u = v then 0 else 1 := by
    by_cases h : u = v
    · simp [d,h]
    rw [if_neg h]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (inj.ne h)))
  refine ⟨(fun u => (q u).re,fun u => (q u).im,d,w),?_,rfl⟩
  exact ⟨by simp [hx],by simp [hx],by simp [hy],by simp [hy],
    fun _ _ => norm_nonneg _,fun u v => norm_sq (q u) (q v),recip,
    (ac_iff m x y q d w (fun _ _ => rfl) recip).mpr ac⟩

/-- In particular the image is a countable union of compact sets.
Only one length coordinate is projected. -/
theorem decomposition (transfer : H1) {n : ℕ} (m : Fin n → ℝ) (x y i j : Fin n)
    (hij : i ≠ j) :
    let S : Set ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) := {z |
      let X := z.1
      let Y := z.2.1
      let d := z.2.2.1
      let w := z.2.2.2
      let U := fun u v => ∑ k ∈ Finset.univ.erase u,
        m k * w k u ^ 3 * (d k v ^ 2 - d k u ^ 2 - d u v ^ 2)
      X x = 0 ∧ Y x = 0 ∧ X y = 1 ∧ Y y = 0 ∧
      (∀ u v, 0 ≤ d u v) ∧
      (∀ u v, d u v ^ 2 = (X u - X v)^2 + (Y u - Y v)^2) ∧
      (∀ u v, d u v * w u v = if u = v then 0 else 1) ∧
      ∀ u v, U u v + U v u = (U x y + U y x) * d u v ^ 2}
    let f := fun z : ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) => z.2.2.1 i j
    let K := fun N : ℕ => f '' (S ∩ Metric.closedBall 0 (N : ℝ))
    (∀ N, IsCompact (K N)) ∧ f '' S = ⋃ N, K N ∧
    ((∀ N, interior (K N) = ∅) ↔
      ∀ l r : ℝ, 0 < l → l < r →
      ∃ t ∈ Set.Ioo l r, ∀ q : Fin n → ℂ, Function.Injective q → q x = 0 → q y = 1 →
        let V := fun u v => ∑ k ∈ Finset.univ.erase u,
          m k / ‖q k - q u‖ ^ 3 * (‖q k - q v‖ ^ 2 - ‖q k - q u‖ ^ 2 - ‖q u - q v‖ ^ 2)
        ‖q i - q j‖ = t → ¬ ∀ u v, V u v + V v u = (V x y + V y x) * ‖q u - q v‖ ^ 2) := by
  intro S f K
  have pos : ∀ z ∈ S, 0 < f z := by
    intro z hz
    obtain ⟨q,inj,_,_,eq,_⟩ := (exact_image m x y i j (f z)).mp ⟨z,hz,rfl⟩
    rw [← eq]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne hij))
  have cont : Continuous f := by unfold f; fun_prop
  obtain ⟨compact,cover,test⟩ := transfer _ 0 S f (polynomial_closed m x y) cont pos
  refine ⟨compact,cover,test.trans ?_⟩
  constructor
  · intro miss l r hl hr
    obtain ⟨t,ht,no⟩ := miss l r hl hr
    refine ⟨t,ht,?_⟩
    intro q inj hx hy V he ac
    exact no ((exact_image m x y i j t).mpr ⟨q,inj,hx,hy,he,ac⟩)
  intro miss l r hl hr
  obtain ⟨t,ht,no⟩ := miss l r hl hr
  refine ⟨t,ht,?_⟩
  intro ht'
  obtain ⟨q,inj,hx,hy,he,ac⟩ := (exact_image m x y i j t).mp ht'
  exact no q inj hx hy he ac

/-- The compact-box criterion is necessary as well as sufficient. -/
theorem criterion (transfer : H1) : OMA.R_wpc_smale_6_central_configurations_R2_H2_R1.H2 ↔ H2 := by
  constructor
  · intro miss n hn m hm x y hxy i j hij p q
    exact (decomposition transfer m x y i j hij).2.2.mpr (miss n hn m hm x y hxy i j hij p q)
  intro thin n hn m hm x y hxy i j hij p q
  exact (decomposition transfer m x y i j hij).2.2.mp (thin n hn m hm x y hxy i j hij p q)

theorem main : H1 → H2 → OMA.R_wpc_smale_6_central_configurations_R2_H2_R1.H2 :=
  fun transfer => (criterion transfer).mpr

end OMA.R_wpc_smale_6_central_configurations_R2_H2_R1_H2_R2
