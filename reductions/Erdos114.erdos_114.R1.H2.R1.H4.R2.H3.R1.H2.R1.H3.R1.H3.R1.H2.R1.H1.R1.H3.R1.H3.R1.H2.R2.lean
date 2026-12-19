import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1

/-!
# Finite corner tests for the midpoint count

Credit: @ihor-sokoliuk

Replace beta by the sum gamma = alpha + beta. The chord errors in
alpha, gamma and f are bounded separately. This reduces the continuous
question to two finite tables of common positive cells at eight corners.
Both tables are left as finite hypotheses. With side lengths 1/40,
1/20 and 1/10, the three interpolation losses sum to 7/400, strictly
below the required corner margin 1/50.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2
open Set

/-- A derivative of Lipschitz constant one gives a quadratic bound on
the error of interpolation between the endpoint values. -/
theorem chord_error (g g' : ℝ → ℝ) (hd : ∀ x, HasDerivAt g (g' x) x)
    (hl : ∀ x y, |g' x - g' y| ≤ |x-y|)
    {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc (0:ℝ) 1) :
    |(1-t)*g a + t*g b - g ((1-t)*a+t*b)| ≤ (b-a)^2/4 := by
  obtain ⟨ht0,ht1⟩ := ht
  rcases hab.eq_or_lt with h|h
  · subst b
    rw [show (1-t)*a+t*a=a by ring,show (1-t)*g a+t*g a=g a by ring]
    simp
  rcases ht0.eq_or_lt with h0|h0
  · subst t; simp; positivity
  rcases ht1.eq_or_lt with h1|h1
  · subst t; simp; positivity
  let z := (1-t)*a+t*b
  have haz : a < z := by dsimp [z]; nlinarith
  have hzb : z < b := by dsimp [z]; nlinarith
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨l,hl',el⟩ := exists_hasDerivAt_eq_slope g g' haz hcont.continuousOn (fun x _ => hd x)
  obtain ⟨r,hr',er⟩ := exists_hasDerivAt_eq_slope g g' hzb hcont.continuousOn (fun x _ => hd x)
  have e1 := (eq_div_iff (sub_ne_zero.mpr haz.ne')).mp el
  have e2 := (eq_div_iff (sub_ne_zero.mpr hzb.ne')).mp er
  have e : (1-t)*g a + t*g b - g z = t*(1-t)*(b-a)*(g' r-g' l) := by
    dsimp [z] at *
    linear_combination (1-t) * e1 - t * e2
  have ha : |g' r - g' l| ≤ b-a :=
    (hl r l).trans (abs_le.mpr (by obtain ⟨_,_⟩ := hl'; obtain ⟨_,_⟩ := hr'; constructor <;> linarith))
  rw [e,abs_mul,abs_of_nonneg (show 0 ≤ t*(1-t)*(b-a) by positivity)]
  exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans (by
    nlinarith [mul_nonneg (sq_nonneg (t-1/2)) (sq_nonneg (b-a))])

private theorem mul_abs_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a*b| ≤ A*B :=
  (abs_mul a b).le.trans (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))

private theorem mul_diff {a b c d A B C D : ℝ} (ha : |a| ≤ A) (hb : |b-d| ≤ B)
    (hc : |a-c| ≤ C) (hd : |d| ≤ D) : |a*b-c*d| ≤ A*B+C*D := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  exact (abs_add_le _ _).trans (add_le_add (mul_abs_bound ha hb) (mul_abs_bound hc hd))

private theorem weighted_abs {a b M t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (ha : |a| ≤ M) (hb : |b| ≤ M) : |(1-t)*a+t*b| ≤ M := by
  have h := (abs_add_le ((1-t)*a) (t*b)).trans (add_le_add
    (mul_abs_bound (le_of_eq (abs_of_nonneg (sub_nonneg.mpr ht.2))) ha)
    (mul_abs_bound (le_of_eq (abs_of_nonneg ht.1)) hb))
  exact h.trans_eq (by ring)

set_option maxHeartbeats 1800000 in
/-- The three shifted angles use the independent coordinates
a = alpha, b = alpha + beta. For interpolation along one coordinate,
all mixed error terms vanish. -/
theorem polynomial_chord {h a₀ a₁ b₀ b₁ f₀ f₁ t : ℝ} (θ : ℝ) (hh : |h| ≤ 1)
    (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁) (hf : f₀ ≤ f₁)
    (hf₀ : |f₀| ≤ 3/2) (hf₁ : |f₁| ≤ 3/2) (ht : t ∈ Icc (0:ℝ) 1) :
  let F := fun a b f : ℝ =>
    Real.sin (5*θ+a)^2*Real.sin (2*θ+b)^2 +
      4/27*f^3*Real.sin (5*θ+a)*Real.sin (3*θ+a)^3 +
      2*h*f*Real.sin (2*θ)*Real.sin (5*θ+a)*Real.sin (2*θ+b) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+a)^2) +
      4*h^3*Real.cos (5*θ+a)*Real.sin (2*θ+b) +
      4*h^4*f*Real.cos (2*θ)-4*h^6
  let D := a₁-a₀
  let G := b₁-b₀
  let H := f₁-f₀
  |(1-t)*F a₀ b₀ f₀+t*F a₁ b₁ f₁-F ((1-t)*a₀+t*a₁) ((1-t)*b₀+t*b₁)
    ((1-t)*f₀+t*f₁)| ≤ 6*D^2+5/2*G^2+3/4*H^2+11/4*D*G+7/2*D*H+1/2*G*H := by
  intro F D G H
  let P := fun x y z M L E : ℝ =>
    |x| ≤ M ∧ |y| ≤ M ∧ |z| ≤ M ∧ |x-y| ≤ L ∧ |(1-t)*x+t*y-z| ≤ E
  have add {x y z M L E u v w A B C : ℝ} (h : P x y z M L E) (k : P u v w A B C) :
      P (x+u) (y+v) (z+w) (M+A) (L+B) (E+C) := by
    obtain ⟨hx,hy,hz,hd,he⟩ := h
    obtain ⟨hu,hv,hw,hf,hg⟩ := k
    refine ⟨(abs_add_le _ _).trans (add_le_add hx hu),(abs_add_le _ _).trans (add_le_add hy hv),
      (abs_add_le _ _).trans (add_le_add hz hw),?_,?_⟩
    · rw [show x+u-(y+v)=(x-y)+(u-v) by ring]
      exact (abs_add_le _ _).trans (add_le_add hd hf)
    rw [show (1-t)*(x+u)+t*(y+v)-(z+w)=((1-t)*x+t*y-z)+((1-t)*u+t*v-w) by ring]
    exact (abs_add_le _ _).trans (add_le_add he hg)
  have sub {x y z M L E u v w A B C : ℝ} (h : P x y z M L E) (k : P u v w A B C) :
      P (x-u) (y-v) (z-w) (M+A) (L+B) (E+C) := by
    have kn : P (-u) (-v) (-w) A B C := by
      obtain ⟨hu,hv,hw,hf,hg⟩ := k
      unfold P
      rw [show -u - -v = -(u-v) by ring,
        show (1-t)* -u + t* -v - -w = -((1-t)*u+t*v-w) by ring]
      simpa only [abs_neg] using And.intro hu (And.intro hv (And.intro hw (And.intro hf hg)))
    simpa only [sub_eq_add_neg] using add h kn
  have mul {x y z M L E u v w A B C : ℝ} (h : P x y z M L E) (k : P u v w A B C) :
      P (x*u) (y*v) (z*w) (M*A) (M*B+L*A) (L*B/4+M*C+E*A) := by
    obtain ⟨hx,hy,hz,hd,he⟩ := h
    obtain ⟨hu,hv,hw,hf,hg⟩ := k
    refine ⟨mul_abs_bound hx hu,mul_abs_bound hy hv,mul_abs_bound hz hw,
      mul_diff hx hf hd hv,?_⟩
    have h1 := mul_diff (weighted_abs ht hx hy) hg he hw
    have h2 : |t*(1-t)| ≤ 1/4 := by
      rw [abs_of_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]
      nlinarith [sq_nonneg (t-1/2)]
    have h3 := mul_abs_bound h2 (mul_abs_bound hd hf)
    rw [show (1-t)*(x*u)+t*(y*v)-z*w=t*(1-t)*((x-y)*(u-v)) +
        (((1-t)*x+t*y)*((1-t)*u+t*v)-z*w) by ring]
    exact (abs_add_le _ _).trans ((add_le_add h3 h1).trans_eq (by ring))
  have sq {x y z M L E : ℝ} (h : P x y z M L E) :
      P (x^2) (y^2) (z^2) (M*M) (M*L+L*M) (L*L/4+M*E+E*M) := by
    simpa only [pow_two] using mul h h
  have cube {x y z M L E : ℝ} (h : P x y z M L E) :
      P (x^3) (y^3) (z^3) (M*M*M) ((M*M)*L+(M*L+L*M)*M)
        ((M*L+L*M)*L/4+(M*M)*E+(L*L/4+M*E+E*M)*M) := by
    simpa only [pow_succ _ 2] using mul (sq h) h
  have const {x M : ℝ} (h : |x| ≤ M) : P x x x M 0 0 := by
    refine ⟨h,h,h,by simp,?_⟩
    rw [show (1-t)*x+t*x-x=0 by ring]; simp
  have trig (g g' : ℝ → ℝ) (dg : ∀ x, HasDerivAt g (g' x) x)
      (dl : ∀ x y, |g' x-g' y| ≤ |x-y|) (gl : ∀ x y, |g x-g y| ≤ |x-y|)
      (gb : ∀ x, |g x| ≤ 1) (q : ℝ) {a b : ℝ} (ab : a ≤ b) :
      P (g (q+a)) (g (q+b)) (g (q+((1-t)*a+t*b))) 1 (b-a) ((b-a)^2/4) := by
    refine ⟨gb _,gb _,gb _,(gl _ _).trans_eq ?_,?_⟩
    · rw [abs_of_nonpos (by linarith : q+a-(q+b) ≤ 0)]; ring
    have hed := chord_error g g' dg dl (add_le_add_right ab q) ht
    rw [show q+((1-t)*a+t*b)=(1-t)*(q+a)+t*(q+b) by ring]
    exact hed.trans_eq (by ring)
  have sn := trig Real.sin Real.cos Real.hasDerivAt_sin Real.abs_cos_sub_cos_le
    Real.abs_sin_sub_sin_le Real.abs_sin_le_one
  have cs := trig Real.cos (fun x => -Real.sin x) Real.hasDerivAt_cos
    (by intro x y; rw [neg_sub_neg,abs_sub_comm]; exact Real.abs_sin_sub_sin_le x y)
    Real.abs_cos_sub_cos_le Real.abs_cos_le_one
  have pf : P f₀ f₁ ((1-t)*f₀+t*f₁) (3/2) (f₁-f₀) 0 :=
    ⟨hf₀,hf₁,weighted_abs ht hf₀ hf₁,by rw [abs_of_nonpos (sub_nonpos.mpr hf)]; exact le_of_eq (by ring),by simp⟩
  have s := sn (5*θ) ha
  have u := sn (3*θ) ha
  have v := sn (2*θ) hb
  have x := cs (5*θ) ha
  have w := const (Real.abs_sin_le_one (2*θ))
  have y := const (Real.abs_cos_le_one (2*θ))
  have h2 := const (show |h^2| ≤ 1 by simpa [pow_two] using mul_abs_bound hh hh)
  have h3 := const (show |h^3| ≤ 1 by simpa [pow_succ] using mul_abs_bound (mul_abs_bound hh hh) hh)
  have h4 := const (show |h^4| ≤ 1 by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hh)
  have h6 := const (show |h^6| ≤ 1 by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hh)
  have c4 := const (show |(4:ℝ)| ≤ 4 by norm_num)
  have c2 := const (show |(2:ℝ)| ≤ 2 by norm_num)
  have c3 := const (show |(4:ℝ)/3| ≤ 4/3 by norm_num)
  have c27 := const (show |(4:ℝ)/27| ≤ 4/27 by norm_num)
  have r1 := mul (sq s) (sq v)
  have r2 := mul (mul (mul c27 (cube pf)) s) (cube u)
  have r3 := mul (mul (mul (mul (mul c2 (const hh)) pf) w) s) v
  have r4 := mul (mul h2 (sq pf)) (sub (sq w) (mul c3 (sq u)))
  have r5 := mul (mul (mul c4 h3) x) v
  have r6 := mul (mul (mul c4 h4) pf) y
  have r7 := mul c4 h6
  have hpoly := sub (add (add (add (add (add r1 r2) r3) r4) r5) r6) r7
  exact hpoly.2.2.2.2.trans_eq (by dsimp [D,G,H]; ring)

private theorem lerp {a b x : ℝ} (hx : x ∈ Icc a b) :
    ∃ t ∈ Icc (0:ℝ) 1, (1-t)*a+t*b=x := by
  obtain ⟨h1,h2⟩ := hx
  rcases (h1.trans h2).eq_or_lt with h|h
  · exact ⟨0,by simp,by linarith⟩
  have hpos := sub_pos.mpr h
  refine ⟨(x-a)/(b-a),⟨div_nonneg (by linarith) hpos.le,(div_le_one hpos).mpr (by linarith)⟩,?_⟩
  field_simp
  ring

private theorem chord_lower {t A B X C E : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (ha : C < A) (hb : C < B) (he : |(1-t)*A+t*B-X| ≤ E) : C-E < X := by
  have h1 := mul_le_mul_of_nonneg_left (min_le_left A B) (sub_nonneg.mpr ht.2)
  have h2 := mul_le_mul_of_nonneg_left (min_le_right A B) ht.1
  linarith only [h1,h2,lt_min ha hb,(le_abs_self _).trans he]

private theorem mix_eq (x t : ℝ) : (1-t)*x+t*x=x := by ring

set_option maxHeartbeats 900000 in
/-- A common margin of 1/50 at all eight corners suffices throughout
a box with side lengths at most 1/40, 1/20 and 1/10. -/
theorem corner_test {θ h a₀ a₁ b₀ b₁ f₀ f₁ a b f : ℝ}
    (hh : |h| ≤ 1) (ha : a ∈ Icc a₀ a₁) (hb : b ∈ Icc b₀ b₁)
    (hf : f ∈ Icc f₀ f₁) (hf₀ : 1/2 ≤ f₀) (hf₁ : f₁ ≤ 3/2)
    (da : a₁-a₀ ≤ 1/40) (db : b₁-b₀ ≤ 1/20) (df : f₁-f₀ ≤ 1/10) :
  let F := fun a b f : ℝ =>
    Real.sin (5*θ+a)^2*Real.sin (2*θ+b)^2 +
      4/27*f^3*Real.sin (5*θ+a)*Real.sin (3*θ+a)^3 +
      2*h*f*Real.sin (2*θ)*Real.sin (5*θ+a)*Real.sin (2*θ+b) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+a)^2) +
      4*h^3*Real.cos (5*θ+a)*Real.sin (2*θ+b) +
      4*h^4*f*Real.cos (2*θ)-4*h^6
  (∀ x ∈ ({a₀,a₁} : Set ℝ), ∀ y ∈ ({b₀,b₁} : Set ℝ), ∀ z ∈ ({f₀,f₁} : Set ℝ),
    1/50 < F x y z) → 0 < F a b f := by
  intro F hcorn
  have ha' := ha.1.trans ha.2
  have hb' := hb.1.trans hb.2
  have hf' := hf.1.trans hf.2
  have he₀ : |f₀| ≤ 3/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have he₁ : |f₁| ≤ 3/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have he : |f| ≤ 3/2 := abs_le.mpr ⟨by linarith [hf.1], by linarith [hf.2]⟩
  obtain ⟨r,hr,er⟩ := lerp ha
  obtain ⟨s,hs,es⟩ := lerp hb
  obtain ⟨t,ht,et⟩ := lerp hf
  have hfine (x) (hx : x ∈ ({a₀,a₁} : Set ℝ)) (y) (hy : y ∈ ({b₀,b₁} : Set ℝ)) :
      1/80 < F x y f := by
    have hl := polynomial_chord θ hh (le_refl x) (le_refl y) hf' he₀ he₁ ht
    dsimp only at hl
    rw [mix_eq x t,mix_eq y t,et] at hl
    apply lt_of_le_of_lt _ (chord_lower ht (hcorn x hx y hy f₀ (by simp))
      (hcorn x hx y hy f₁ (by simp)) hl)
    nlinarith [sq_le_sq₀ (sub_nonneg.mpr hf') (by norm_num : (0:ℝ) ≤ 1/10) |>.mpr df]
  have hmid (x) (hx : x ∈ ({a₀,a₁} : Set ℝ)) : 1/160 < F x b f := by
    have hl := polynomial_chord θ hh (le_refl x) hb' (le_refl f) he he hs
    dsimp only at hl
    rw [mix_eq x s,es,mix_eq f s] at hl
    apply lt_of_le_of_lt _ (chord_lower hs (hfine x hx b₀ (by simp)) (hfine x hx b₁ (by simp)) hl)
    nlinarith [sq_le_sq₀ (sub_nonneg.mpr hb') (by norm_num : (0:ℝ) ≤ 1/20) |>.mpr db]
  have hl := polynomial_chord θ hh ha' (le_refl b) (le_refl f) he he hr
  dsimp only at hl
  rw [er,mix_eq b r,mix_eq f r] at hl
  apply lt_of_le_of_lt _ (chord_lower hr (hmid a₀ (by simp)) (hmid a₁ (by simp)) hl)
  nlinarith [sq_le_sq₀ (sub_nonneg.mpr ha') (by norm_num : (0:ℝ) ≤ 1/40) |>.mpr da]

private theorem bracket (l d x : ℝ) (h : l ≤ x) (N : ℕ) (hN : 0 < N)
    (hup : x ≤ l+N*d) : ∃ i < N, x ∈ Icc (l+i*d) (l+(i+1 : ℝ)*d) := by
  induction N with
  | zero => omega
  | succ N ih =>
    push_cast at hup
    by_cases hc : N = 0
    · subst N
      refine ⟨0,by decide,?_⟩
      simpa using And.intro h hup
    by_cases hl : x ≤ l+N*d
    · obtain ⟨i,hi,hx⟩ := ih (by omega) hl
      exact ⟨i,by omega,hx⟩
    exact ⟨N,by omega,le_of_not_ge hl,hup⟩

/-- Finite common-corner counts for negative heights. -/
def H1 : Prop :=
  ∀ i : ℕ, i < 4 → ∀ j : ℕ, j < 10 → ∀ k : ℕ, k < 10 →
    let u := Real.pi / 512
    let A := ({160*u+i*(4*u),160*u+(i+1:ℝ)*(4*u)} : Set ℝ)
    let B := ({352*u+j*(8*u),352*u+(j+1:ℝ)*(8*u)} : Set ℝ)
    let C := ({1/2+(k:ℝ)*(1/10),1/2+(k+1:ℝ)*(1/10)} : Set ℝ)
    ∃ s : ℕ → Finset ℕ,
      (∀ r < 448, s r ⊆ Finset.range 256) ∧
      (∀ r < 448, ∀ c ∈ s r, 96 ≤ r ∧ r < 224 ∧
        ∀ a ∈ A, ∀ b ∈ B, ∀ f ∈ C,
        let θ := (2*(c:ℝ)+1)*u
        let h := (2*(r:ℝ)+1-448)*(1/256)
        1/50 < Real.sin (5*θ+a)^2*Real.sin (2*θ+b)^2 +
          4/27*f^3*Real.sin (5*θ+a)*Real.sin (3*θ+a)^3 +
          2*h*f*Real.sin (2*θ)*Real.sin (5*θ+a)*Real.sin (2*θ+b) +
          h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+a)^2) +
          4*h^3*Real.cos (5*θ+a)*Real.sin (2*θ+b) +
          4*h^4*f*Real.cos (2*θ)-4*h^6) ∧
      13500 ≤ ∑ r ∈ Finset.range 448, (s r).card

/-- Finite common-corner counts for positive heights. -/
def H2 : Prop :=
  ∀ i : ℕ, i < 4 → ∀ j : ℕ, j < 10 → ∀ k : ℕ, k < 10 →
    let u := Real.pi / 512
    let A := ({160*u+i*(4*u),160*u+(i+1:ℝ)*(4*u)} : Set ℝ)
    let B := ({352*u+j*(8*u),352*u+(j+1:ℝ)*(8*u)} : Set ℝ)
    let C := ({1/2+(k:ℝ)*(1/10),1/2+(k+1:ℝ)*(1/10)} : Set ℝ)
    ∃ s : ℕ → Finset ℕ,
      (∀ r < 448, s r ⊆ Finset.range 256) ∧
      (∀ r < 448, ∀ c ∈ s r, 224 ≤ r ∧ r < 352 ∧
        ∀ a ∈ A, ∀ b ∈ B, ∀ f ∈ C,
        let θ := (2*(c:ℝ)+1)*u
        let h := (2*(r:ℝ)+1-448)*(1/256)
        1/50 < Real.sin (5*θ+a)^2*Real.sin (2*θ+b)^2 +
          4/27*f^3*Real.sin (5*θ+a)*Real.sin (3*θ+a)^3 +
          2*h*f*Real.sin (2*θ)*Real.sin (5*θ+a)*Real.sin (2*θ+b) +
          h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+a)^2) +
          4*h^3*Real.cos (5*θ+a)*Real.sin (2*θ+b) +
          4*h^4*f*Real.cos (2*θ)-4*h^6) ∧
      12492 ≤ ∑ r ∈ Finset.range 448, (s r).card

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 α ha β hb f hf
  let u := Real.pi/512
  have hu' : u ≤ 1/160 := by dsimp [u]; linarith [Real.pi_lt_d2]
  obtain ⟨i,hi,hx⟩ := bracket (160*u) (4*u) α ha.1 4 (by decide)
    (by norm_num; dsimp [u]; linarith [ha.2])
  obtain ⟨j,hj,hy⟩ := bracket (352*u) (8*u) (α+β) (by dsimp [u]; linarith [ha.1,hb.1])
    10 (by decide) (by norm_num; dsimp [u]; linarith [ha.2,hb.2])
  obtain ⟨k,hk,hz⟩ := bracket (1/2) (1/10) f (by linarith [hf.1])
    10 (by decide) (by norm_num; linarith [hf.2])
  have hz0 : (1:ℝ)/2 ≤ 1/2+(k:ℝ)*(1/10) := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hz1 : (1:ℝ)/2+(k+1:ℝ)*(1/10) ≤ 3/2 := by
    have hk' : (k:ℝ) ≤ 9 := by exact_mod_cast (by omega : k ≤ 9)
    linarith
  obtain ⟨s,hs,hs',hsc⟩ := h1 i hi j hj k hk
  obtain ⟨t,ht,ht',htc⟩ := h2 i hi j hj k hk
  refine ⟨fun r => s r ∪ t r,fun r hr => Finset.union_subset (hs r hr) (ht r hr),?_,?_⟩
  · intro r hr c hc
    let θ := (2*(c:ℝ)+1)*u
    let h := (2*(r:ℝ)+1-448)*(1/256)
    have hrange : 96 ≤ r ∧ r < 352 := by
      rcases Finset.mem_union.mp hc with h|h
      · obtain ⟨h₁,h₂,_⟩ := hs' r hr c h
        omega
      obtain ⟨h₁,h₂,_⟩ := ht' r hr c h
      omega
    have hh : |h| ≤ 1 := by
      have h₁ : (96:ℝ) ≤ r := by exact_mod_cast hrange.1
      have h₂ : (r:ℝ) ≤ 351 := by exact_mod_cast (by omega : r ≤ 351)
      dsimp [h]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hc' := corner_test (θ := θ) hh hx hy hz hz0 hz1 (by linarith) (by linarith) (by linarith)
    dsimp only
    rw [add_assoc _ α β]
    apply hc'
    rcases Finset.mem_union.mp hc with h|h
    · exact (hs' r hr c h).2.2
    exact (ht' r hr c h).2.2
  have hdis : ∀ r ∈ Finset.range 448, Disjoint (s r) (t r) := by
    intro r hr
    have hrr := Finset.mem_range.mp hr
    refine Finset.disjoint_left.mpr ?_
    intro c h₁ h₂
    exact ((hs' r hrr c h₁).2.1).not_ge (ht' r hrr c h₂).1
  calc
    25992 = 13500 + 12492 := by decide
    _ ≤ _ := by
      apply le_trans (Nat.add_le_add hsc htc)
      rw [← Finset.sum_add_distrib]
      exact le_of_eq (Finset.sum_congr rfl (fun r hr => (Finset.card_union_of_disjoint (hdis r hr)).symm))

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2
