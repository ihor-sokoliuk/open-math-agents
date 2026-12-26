import OMAReductions.R_arxiv_2502_10152_R1

-- Credit: @ihor-sokoliuk
/-!
# A polynomial test for seven logarithmic Fekete points

The parent reduction
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2502.10152.R1.lean
supplies the strict bound, the whole parallel-latitude exception and
the coordinate formula for squared distances.

Index zero is the pole. Coordinates zero at that index are placeholders.
Point one lies on the nonnegative horizontal ray in the plane. The other
five plane points are unrestricted, leaving eleven real variables.
-/

namespace OMA.R_arxiv_2502_10152_R1_H2_R1

open Finset OMA.S_arxiv_2502_10152
open scoped RealInnerProductSpace

/-- Realizability of an off-diagonal squared-distance array by distinct
unit vectors is equivalent to normalized planar realizability. -/
def H1 : Prop :=
  ∀ d : Fin 7 → Fin 7 → ℝ, (∀ i j, i ≠ j → 0 < d i j) →
    ((∃ y : Configuration, OnSphere y ∧
        ∀ i j, i ≠ j → d i j = dist (y i) (y j) ^ 2) ↔
    ∃ X Y : Fin 7 → ℝ, X 0 = 0 ∧ Y 0 = 0 ∧ Y 1 = 0 ∧ 0 ≤ X 1 ∧
    let D := fun i : Fin 7 => 1 + X i ^ 2 + Y i ^ 2
    let F := fun i j : Fin 7 => if i=0 ∨ j=0 then (1:ℝ)
      else (X i-X j)^2 + (Y i-Y j)^2
    ∀ i j : Fin 7, i ≠ j → d i j * (D i * D j) = 4 * F i j)

/-- A strict polynomial bound. The exclusion compares the other five
distances to a pole pairwise, without specifying their common value. -/
def H2 : Prop :=
  ∀ X Y : Fin 7 → ℝ, X 0 = 0 → Y 0 = 0 → Y 1 = 0 → 0 ≤ X 1 →
    let D := fun i : Fin 7 => 1 + X i ^ 2 + Y i ^ 2
    let F := fun i j : Fin 7 => if i=0 ∨ j=0 then (1:ℝ)
      else (X i-X j)^2 + (Y i-Y j)^2
    (∀ i j, i ≠ j → 0 < F i j) →
    (¬ ∃ a b : Fin 7, a ≠ b ∧ F a b = D a * D b ∧
      ∀ j k : Fin 7, j ≠ a → j ≠ b → k ≠ a → k ≠ b →
        F j a * D k = F k a * D j) →
    4^21 * (∏ i : Fin 7, ∏ j ∈ univ.filter (fun j => i < j), F i j) <
      12800000 * ∏ i : Fin 7, D i ^ 6

theorem norm_sq (u : Space) : ‖u‖^2 = (u 0)^2 + (u 1)^2 + (u 2)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- Inverse stereographic projection onto the sphere minus the marked pole.
The two identities record the squared distances to the pole and to a
second projected point with denominators cleared. -/
theorem chart :
    let D := fun x y : ℝ => 1 + x^2 + y^2
    ∃ (N : Space) (g : ℝ → ℝ → Space), ‖N‖ = 1 ∧
      (∀ x y, ‖g x y‖ = 1) ∧
      (∀ u : Space, ‖u‖ = 1 → u ≠ N → ∃ x y, g x y = u) ∧
      (∀ x y, dist N (g x y) ^ 2 * D x y = 4) ∧
      ∀ x y a b, dist (g x y) (g a b) ^ 2 * (D x y * D a b) =
        4 * ((x-a)^2 + (y-b)^2) := by
  intro D
  let N : Space := WithLp.toLp 2 ![0,0,1]
  let g : ℝ → ℝ → Space := fun x y =>
    WithLp.toLp 2 ![2*x/D x y, 2*y/D x y, 1-2/D x y]
  have pd (x y : ℝ) : 0 < D x y := by unfold D; positivity
  refine ⟨N,g,?_,?_,?_,?_,?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1), norm_sq]
    change (0:ℝ)^2 + 0^2 + 1^2 = 1^2
    norm_num
  · intro x y
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1), norm_sq]
    change (2*x/D x y)^2 + (2*y/D x y)^2 + (1-2/D x y)^2 = 1^2
    field_simp [(pd x y).ne']
    unfold D
    ring
  · intro u hu hn
    have h : (u 0)^2 + (u 1)^2 + (u 2)^2 = 1 := by rw [← norm_sq, hu, one_pow]
    have hz : 1-u 2 ≠ 0 := by
      intro he
      have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 1)]
      have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0)]
      have h2 : u 2 = 1 := by linarith
      apply hn
      ext i
      fin_cases i <;> simp [N,h0,h1,h2]
    refine ⟨u 0/(1-u 2),u 1/(1-u 2),?_⟩
    have den : D (u 0/(1-u 2)) (u 1/(1-u 2)) = 2/(1-u 2) := by
      unfold D
      field_simp
      nlinarith
    unfold g
    rw [den]
    ext i
    fin_cases i <;> simp <;> field_simp
  · intro x y
    unfold N g
    rw [OMA.R_arxiv_2502_10152_R1.dist_sq_toLp]
    change ((0-2*x/D x y)^2 + (0-2*y/D x y)^2 + (1-(1-2/D x y))^2)*D x y = 4
    field_simp [(pd x y).ne']
    unfold D
    ring
  · intro x y a b
    unfold g
    rw [OMA.R_arxiv_2502_10152_R1.dist_sq_toLp]
    change ((2*x/D x y-2*a/D a b)^2 + (2*y/D x y-2*b/D a b)^2 +
      ((1-2/D x y)-(1-2/D a b))^2)*(D x y*D a b) = 4*((x-a)^2+(y-b)^2)
    field_simp [(pd x y).ne',(pd a b).ne']
    unfold D
    ring

/-- Rotate all planar coordinates together. If point one is the origin,
leave the plane unchanged. -/
theorem fix_ray (x y : Fin 7 → ℝ) :
    ∃ X Y : Fin 7 → ℝ, Y 1 = 0 ∧ 0 ≤ X 1 ∧
      (∀ i, (X i)^2 + (Y i)^2 = (x i)^2 + (y i)^2) ∧
      ∀ i j, (X i-X j)^2 + (Y i-Y j)^2 = (x i-x j)^2 + (y i-y j)^2 := by
  let R := (x 1)^2 + (y 1)^2
  have nonneg : 0 ≤ R := by unfold R; positivity
  rcases nonneg.eq_or_lt with h|h
  · unfold R at h
    have hx : x 1 = 0 := by nlinarith [sq_nonneg (y 1)]
    have hy : y 1 = 0 := by nlinarith [sq_nonneg (x 1)]
    exact ⟨x,y,hy,hx.ge,fun _ => rfl,fun _ _ => rfl⟩
  let r := Real.sqrt R
  have hr : 0 < r := Real.sqrt_pos.mpr h
  have hr2 : r^2 = (x 1)^2 + (y 1)^2 := Real.sq_sqrt nonneg
  let X := fun i => (x 1*x i + y 1*y i)/r
  let Y := fun i => (x 1*y i - y 1*x i)/r
  refine ⟨X,Y,?_,?_,?_,?_⟩
  · unfold Y
    rw [mul_comm, sub_self, zero_div]
  · unfold X
    rw [← sq, ← sq]
    exact div_nonneg nonneg hr.le
  · intro i
    unfold X Y
    field_simp
    rw [hr2]
    ring
  · intro i j
    unfold X Y
    field_simp
    rw [hr2]
    ring

theorem pole_array (N : Space) (g : ℝ → ℝ → Space)
    (pole : ∀ x y, dist N (g x y) ^ 2 * (1+x^2+y^2) = 4)
    (chord : ∀ x y a b, dist (g x y) (g a b) ^ 2 * ((1+x^2+y^2)*(1+a^2+b^2)) =
      4 * ((x-a)^2+(y-b)^2))
    (X Y : Fin 7 → ℝ) (hx : X 0 = 0) (hy : Y 0 = 0) :
    let D := fun i : Fin 7 => 1 + X i ^ 2 + Y i ^ 2
    let F := fun i j : Fin 7 => if i=0 ∨ j=0 then (1:ℝ)
      else (X i-X j)^2 + (Y i-Y j)^2
    let v : Configuration := fun i => if i=0 then N else g (X i) (Y i)
    ∀ i j, i ≠ j → dist (v i) (v j) ^ 2 * (D i * D j) = 4 * F i j := by
  intro D F v i j hij
  by_cases hi : i = 0
  · subst i
    have hj := Ne.symm hij
    simpa [D,F,v,hx,hy,hj] using pole (X j) (Y j)
  by_cases hj : j = 0
  · subst j
    simpa [D,F,v,hx,hy,hi,dist_comm N] using pole (X i) (Y i)
  simpa [D,F,v,hi,hj] using chord (X i) (Y i) (X j) (Y j)

/-- When an orthogonal plane change preserves radii and chords,
the same squared-distance array is represented. -/
theorem ray_array (d : Fin 7 → Fin 7 → ℝ) (x y : Fin 7 → ℝ)
    (hx : x 0 = 0) (hy : y 0 = 0)
    (h :
      let D := fun i : Fin 7 => 1 + x i ^ 2 + y i ^ 2
      let F := fun i j : Fin 7 => if i=0 ∨ j=0 then (1:ℝ)
        else (x i-x j)^2 + (y i-y j)^2
      ∀ i j : Fin 7, i ≠ j → d i j * (D i * D j) = 4 * F i j) :
    ∃ X Y : Fin 7 → ℝ, X 0 = 0 ∧ Y 0 = 0 ∧ Y 1 = 0 ∧ 0 ≤ X 1 ∧
    let D := fun i : Fin 7 => 1 + X i ^ 2 + Y i ^ 2
    let F := fun i j : Fin 7 => if i=0 ∨ j=0 then (1:ℝ)
      else (X i-X j)^2 + (Y i-Y j)^2
    ∀ i j : Fin 7, i ≠ j → d i j * (D i * D j) = 4 * F i j := by
  obtain ⟨X,Y,hY,hX,radii,chords⟩ := fix_ray x y
  have h0 := radii 0
  rw [hx,hy] at h0
  refine ⟨X,Y,by nlinarith [sq_nonneg (Y 0)],by nlinarith [sq_nonneg (X 0)],hY,hX,?_⟩
  intro D F i j hij
  have den (a : Fin 7) : D a = 1 + x a ^ 2 + y a ^ 2 := by
    unfold D
    rw [add_assoc, radii, add_assoc]
  unfold F
  rw [den, den, chords]
  exact h i j hij

/-- Every vertex occurs in exactly six unordered pairs. -/
theorem denominators (D : Fin 7 → ℝ) :
    (∏ i : Fin 7, ∏ j ∈ univ.filter (fun j => i < j), D i * D j) =
      ∏ i, D i ^ 6 := by
  simp_rw [prod_mul_distrib]
  have flip : (∏ i : Fin 7, ∏ j ∈ univ.filter (fun j => i < j), D j) =
      ∏ j : Fin 7, ∏ _i ∈ univ.filter (fun i => i < j), D j := by
    simp_rw [prod_filter]
    rw [prod_comm]
  rw [flip, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [prod_const, prod_const, ← pow_add]
  have degree : (univ.filter (fun j => i < j)).card +
      (univ.filter (fun j => j < i)).card = 6 := by fin_cases i <;> decide
  rw [degree]

theorem objective_test (v : Configuration) (D : Fin 7 → ℝ) (F : Fin 7 → Fin 7 → ℝ)
    (pos : ∀ i, 0 < D i) (eq : ∀ i j : Fin 7, i ≠ j → dist (v i) (v j) ^ 2 * (D i * D j) = 4 * F i j) :
    objective v < 12800000 ↔
    4^21 * (∏ i : Fin 7, ∏ j ∈ univ.filter (fun j => i < j), F i j) <
      12800000 * ∏ i : Fin 7, D i ^ 6 := by
  have den : 0 < ∏ i, D i ^ 6 := prod_pos fun i _ => pow_pos (pos i) _
  rw [← mul_lt_mul_iff_left₀ den]
  have key : objective v * (∏ i, D i ^ 6) =
      ∏ i : Fin 7, ∏ j ∈ univ.filter (fun j => i < j), 4 * F i j := by
    rw [← denominators, objective, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j hj => eq i j (mem_filter.mp hj).2.ne
  rw [key]
  simp_rw [prod_mul_distrib, prod_const]
  rw [prod_pow_eq_pow_sum]
  have edges : (∑ i : Fin 7, (univ.filter (fun j => i < j)).card) = 21 := by decide
  rw [edges]

theorem unit_chord {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    dist u v ^ 2 = 2 - 2*inner ℝ u v := by
  rw [dist_eq_norm, norm_sub_sq_real, hu, hv]
  ring

theorem antipodes {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    v = -u ↔ dist u v ^ 2 = 4 := by
  have h : ‖u+v‖^2 + dist u v ^ 2 = 4 := by
    rw [unit_chord hu hv, norm_add_sq_real, hu, hv]
    ring
  constructor
  · rintro rfl
    simpa using h
  intro d
  have hz : ‖u+v‖ = 0 := by nlinarith
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact norm_eq_zero.mp hz)

/-- The distance test includes every latitude, with either ordering
of the antipodal pair and without any particular choice of labels. -/
theorem exception_iff (v : Configuration) (hv : OnSphere v)
    (D : Fin 7 → ℝ) (F : Fin 7 → Fin 7 → ℝ)
    (pos : ∀ i, 0 < D i) (eq : ∀ i j : Fin 7, i ≠ j → dist (v i) (v j) ^ 2 * (D i * D j) = 4 * F i j) :
    (∃ (a b : Fin 7) (c : ℝ), a ≠ b ∧ v b = -v a ∧
      ∀ j : Fin 7, j ≠ a → j ≠ b → inner ℝ (v j) (v a) = c) ↔
    ∃ a b : Fin 7, a ≠ b ∧ F a b = D a * D b ∧
      ∀ j k : Fin 7, j ≠ a → j ≠ b → k ≠ a → k ≠ b →
        F j a * D k = F k a * D j := by
  have pole (a b : Fin 7) (hab : a ≠ b) :
      v b = -v a ↔ F a b = D a * D b := by
    rw [antipodes (hv.2 a) (hv.2 b)]
    have E := eq a b hab
    constructor
    · intro h
      rw [h] at E
      linarith
    · intro h
      rw [h] at E
      exact mul_right_cancel₀ (mul_pos (pos a) (pos b)).ne' E
  have same (a j k : Fin 7) (hj : j ≠ a) (hk : k ≠ a) :
      inner ℝ (v j) (v a) = inner ℝ (v k) (v a) ↔ F j a * D k = F k a * D j := by
    have ratio (i : Fin 7) (hi : i ≠ a) :
        2 - 2 * inner ℝ (v i) (v a) = 4 * F i a / (D i * D a) := by
      rw [← unit_chord (hv.2 i) (hv.2 a)]
      exact (eq_div_iff (mul_pos (pos i) (pos a)).ne').mpr (eq i a hi)
    rw [show (inner ℝ (v j) (v a) = inner ℝ (v k) (v a)) ↔
      2-2*inner ℝ (v j) (v a) = 2-2*inner ℝ (v k) (v a) by constructor <;> intro <;> linarith,
      ratio j hj, ratio k hk]
    rw [div_eq_div_iff (mul_pos (pos j) (pos a)).ne' (mul_pos (pos k) (pos a)).ne']
    have nz : 4 * D a ≠ 0 := (mul_pos (by norm_num) (pos a)).ne'
    constructor
    · intro h
      apply mul_left_cancel₀ nz
      linear_combination h
    intro h
    linear_combination 4 * D a * h
  constructor
  · rintro ⟨a,b,c,hab,hpole,h⟩
    exact ⟨a,b,hab,(pole a b hab).mp hpole,fun j k hj hj' hk hk' =>
      (same a j k hj hk).mp ((h j hj hj').trans (h k hk hk').symm)⟩
  · rintro ⟨a,b,hab,hpole,h⟩
    have other : ∃ k : Fin 7, k ≠ a ∧ k ≠ b := by
      by_cases h0 : (0:Fin 7) ≠ a ∧ (0:Fin 7) ≠ b
      · exact ⟨0,h0⟩
      by_cases h1 : (1:Fin 7) ≠ a ∧ (1:Fin 7) ≠ b
      · exact ⟨1,h1⟩
      exact ⟨2,by omega⟩
    obtain ⟨k,hk,hk'⟩ := other
    exact ⟨a,b,inner ℝ (v k) (v a),hab,(pole a b hab).mpr hpole, fun j hj hj' =>
      (same a j k hj hk).mpr (h j k hj hj' hk hk')⟩

/-- The polynomial inequality and the spherical strict bound are
equivalent, preserving every off-diagonal distance. -/
theorem criterion (realize : H1) : OMA.R_arxiv_2502_10152_R1.H2 ↔ H2 := by
  constructor
  · intro sphere X Y hx hy hY hX D F hF ex
    have pd (i : Fin 7) : 0 < D i := by unfold D; positivity
    let d := fun i j : Fin 7 => 4 * F i j / (D i * D j)
    have pos (i j : Fin 7) (h : i ≠ j) : 0 < d i j :=
      div_pos (mul_pos (by norm_num) (hF i j h)) (mul_pos (pd i) (pd j))
    have h : ∀ i j : Fin 7, i ≠ j → d i j * (D i * D j) = 4 * F i j :=
      fun i j _ => div_mul_cancel₀ _ (mul_pos (pd i) (pd j)).ne'
    obtain ⟨v,hv,he⟩ := (realize d pos).mpr ⟨X,Y,hx,hy,hY,hX,h⟩
    have eq : ∀ i j : Fin 7, i ≠ j → dist (v i) (v j) ^ 2 * (D i * D j) = 4 * F i j := by
      intro i j hij
      rw [← he i j hij]
      exact h i j hij
    exact (objective_test v D F pd eq).mp
      (sphere v hv (fun h' => ex ((exception_iff v hv D F pd eq).mp h')))
  · intro plane v hv ex
    let d := fun i j => dist (v i) (v j) ^ 2
    have pos (i j : Fin 7) (h : i ≠ j) : 0 < d i j :=
      pow_pos (dist_pos.mpr (fun he => h (hv.1 he))) _
    obtain ⟨X,Y,hx,hy,hY,hX,eq⟩ := (realize d pos).mp ⟨v,hv,fun _ _ _ => rfl⟩
    let D := fun i : Fin 7 => 1 + X i ^ 2 + Y i ^ 2
    let F := fun i j : Fin 7 => if i=0 ∨ j=0 then (1:ℝ)
      else (X i-X j)^2 + (Y i-Y j)^2
    have pd (i : Fin 7) : 0 < D i := by unfold D; positivity
    have hF (i j : Fin 7) (h : i ≠ j) : 0 < F i j := by
      have e : d i j * (D i * D j) = 4 * F i j := eq i j h
      have p := mul_pos (pos i j h) (mul_pos (pd i) (pd j))
      linarith
    exact (objective_test v D F pd eq).mpr
      (plane X Y hx hy hY hX hF (fun h => ex ((exception_iff v hv D F pd eq).mpr h)))

theorem main : H1 → H2 → OMA.R_arxiv_2502_10152_R1.H2 :=
  fun realize => (criterion realize).mpr

end OMA.R_arxiv_2502_10152_R1_H2_R1
