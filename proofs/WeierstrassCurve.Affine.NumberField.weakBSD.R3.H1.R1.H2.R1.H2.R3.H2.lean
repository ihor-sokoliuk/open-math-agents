import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R3

/-! # Holomorphic interpolation and meromorphic gluing on expanding disks -/
open Filter Set Metric
open scoped Topology
namespace DiskInterpolation

def disk (c : ℝ) (n : ℕ) : Set ℂ := ball (c : ℂ) ((n:ℝ)+2)

def rayDomain (c : ℝ) : Set ℂ := {z | c-1 < z.re}

noncomputable def sample (c : ℝ) (j : ℕ) : ℂ := ((c + 1/((j:ℝ)+1) : ℝ) : ℂ)

/-- A uniform summable bound on the polynomial increments, interpolation
of sampled values, and separation at denominator roots using partial sums. -/
def ExpansionData (f : ℂ → ℂ) (c : ℝ) : Prop :=
  AnalyticOnNhd ℂ f (rayDomain c) ∧
  ∀ n : ℕ, ∃ Q : Polynomial ℂ, ∃ P : ℕ → Polynomial ℂ, ∃ u : ℕ → ℝ,
    Q.eval (c:ℂ)=1 ∧ Summable u ∧
    (∀ j z, z ∈ disk c n → ‖(P j).eval z‖ ≤ u j) ∧
    (∀ j, Tendsto (fun m : ℕ => ∑ i ∈ Finset.range m, (P i).eval (sample c j))
       atTop (𝓝 (f (sample c j) * Q.eval (sample c j)))) ∧
    (∀ z ∈ disk c n, Q.eval z=0 → ∃ ε : ℝ, 0<ε ∧
       ∃ᶠ m : ℕ in atTop, ε ≤ ‖∑ i ∈ Finset.range m, (P i).eval z‖)

private theorem center_mem (c : ℝ) (n : ℕ) : (c:ℂ) ∈ disk c n := by
  apply Metric.mem_ball_self
  positivity

private theorem sample_limit (c : ℝ) : Tendsto (sample c) atTop (𝓝[≠] (c:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun n : ℕ => c+1/((n:ℝ)+1)) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact h.ofReal
  · apply Eventually.of_forall
    intro j
    change ((c+1/((j:ℝ)+1) : ℝ) : ℂ) ≠ (c:ℂ)
    exact fun eq => (by positivity : 0 < 1/((j:ℝ)+1)).ne'
      (by linarith [Complex.ofReal_inj.mp eq])

private theorem polynomial_analytic (q : Polynomial ℂ) (s : Set ℂ) :
    AnalyticOnNhd ℂ (fun z => q.eval z) s :=
  (AnalyticOnNhd.eval_polynomial q).mono (subset_univ _)

private theorem make_numerator (f : ℂ → ℂ) (c : ℝ) (n : ℕ) (Q : Polynomial ℂ)
    (P : ℕ → Polynomial ℂ) (u : ℕ → ℝ) (hu : Summable u)
    (bound : ∀ j z, z ∈ disk c n → ‖(P j).eval z‖ ≤ u j)
    (samples : ∀ j, Tendsto (fun m : ℕ => ∑ i ∈ Finset.range m, (P i).eval (sample c j))
      atTop (𝓝 (f (sample c j)*Q.eval (sample c j))))
    (sep : ∀ z ∈ disk c n, Q.eval z=0 → ∃ ε : ℝ, 0<ε ∧
        ∃ᶠ m : ℕ in atTop, ε ≤ ‖∑ i ∈ Finset.range m, (P i).eval z‖) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (disk c n) ∧
      (∀ᶠ j : ℕ in atTop, g (sample c j)=f (sample c j)*Q.eval (sample c j)) ∧
      (∀ z ∈ disk c n, Q.eval z=0 → g z≠0) := by
  let g := fun z : ℂ => ∑' i, (P i).eval z
  have limit : TendstoUniformlyOn (fun m z => ∑ i ∈ Finset.range m, (P i).eval z)
      g atTop (disk c n) := tendstoUniformlyOn_tsum_nat hu bound
  have ho : IsOpen (disk c n) := isOpen_ball
  refine ⟨g,?_,?_,?_⟩
  · apply (Complex.analyticOnNhd_iff_differentiableOn ho).mpr
    apply limit.tendstoLocallyUniformlyOn.differentiableOn _ ho
    exact Eventually.of_forall fun _ => DifferentiableOn.fun_sum fun i _ => (P i).differentiableOn
  · have near := (tendsto_nhds_of_tendsto_nhdsWithin (sample_limit c)).eventually
        (ho.mem_nhds (center_mem c n))
    filter_upwards [near] with j hj
    exact tendsto_nhds_unique (limit.tendsto_at hj) (samples j)
  · intro z hz root zero
    obtain ⟨ε,hε,large⟩ := sep z hz root
    have hle := ge_of_tendsto_of_frequently (limit.tendsto_at hz).norm large
    simp [zero,not_le.mpr hε] at hle

private theorem quotients_agree {a b q r : ℂ} (cross : a*r=b*q)
    (left : q=0 → a≠0) (right : r=0 → b≠0) : a/q=b/r := by
  by_cases hq : q=0
  · have hr : r=0 := by
      apply (mul_eq_zero.mp _).resolve_left (left hq)
      simpa [hq] using cross
    simp [hr,hq]
  · have hr : r≠0 := by
      intro zero
      exact (right zero) ((mul_eq_zero.mp (by simpa [zero] using cross.symm)).resolve_right hq)
    exact (div_eq_div_iff hq hr).mpr cross

theorem continuation (f : ℂ → ℂ) (c : ℝ) (data : ExpansionData f c) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ EqOn L f (rayDomain c) := by
  classical
  obtain ⟨hf,hdata⟩ := data
  choose Q P u _ hu bounds samples sep using hdata
  choose g hg hs hn using fun n => make_numerator f c n (Q n) (P n) (u n)
    (hu n) (bounds n) (samples n) (sep n)
  let F := fun n (z : ℂ) => g n z/(Q n).eval z
  have compat : ∀ n m, EqOn (F n) (F m) (disk c n ∩ disk c m) := by
    intro n m
    let U := disk c n ∩ disk c m
    have convexU : Convex ℝ U := (convex_ball _ _).inter (convex_ball _ _)
    have left : AnalyticOnNhd ℂ (fun z => g n z*(Q m).eval z) U :=
      ((hg n).mono inter_subset_left).mul (polynomial_analytic _ _)
    have right : AnalyticOnNhd ℂ (fun z => g m z*(Q n).eval z) U :=
      ((hg m).mono inter_subset_right).mul (polynomial_analytic _ _)
    have near : ∃ᶠ z in 𝓝[≠] (c:ℂ), g n z*(Q m).eval z=g m z*(Q n).eval z := by
      apply (sample_limit c).frequently
      apply Eventually.frequently
      filter_upwards [hs n,hs m] with j h1 h2
      rw [h1,h2]
      ring
    have eq := left.eqOn_of_preconnected_of_frequently_eq right convexU.isPreconnected
      (show (c:ℂ)∈U from ⟨center_mem c n,center_mem c m⟩) near
    intro z hz
    exact quotients_agree (eq hz) (hn n z hz.1) (hn m z hz.2)
  have covers (z : ℂ) : ∃ i : ℕ, z ∈ disk c i := by
    obtain ⟨i,hi⟩ := exists_nat_gt (dist z (c:ℂ))
    exact ⟨i,show dist z (c:ℂ)<(i:ℝ)+2 by linarith⟩
  choose idx hidx using covers
  let L := fun z => F (idx z) z
  have local_eq (n : ℕ) : EqOn (F n) L (disk c n) := fun z hz =>
    compat n (idx z) ⟨hz,hidx z⟩
  refine ⟨L,?_,?_⟩
  · intro z
    let n := idx z
    have hz : z∈disk c n := hidx z
    have hm : MeromorphicAt (F n) z := ((hg n z hz).meromorphicAt).div
      ((polynomial_analytic (Q n) (disk c n) z hz).meromorphicAt)
    apply hm.congr
    apply EventuallyEq.filter_mono _ nhdsWithin_le_nhds
    exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) (fun _ hw => local_eq n hw)
  · intro z hz
    let n := idx z
    let U := disk c n ∩ rayDomain c
    have convexU : Convex ℝ U := (convex_ball _ _).inter (convex_halfSpace_re_gt _)
    have left : AnalyticOnNhd ℂ (g n) U := (hg n).mono inter_subset_left
    have right : AnalyticOnNhd ℂ (fun w => f w*(Q n).eval w) U :=
      (hf.mono inter_subset_right).mul (polynomial_analytic _ _)
    have center : (c:ℂ) ∈ U := ⟨center_mem c n,by change c-1<c; linarith⟩
    have eq := left.eqOn_of_preconnected_of_frequently_eq right convexU.isPreconnected
      center ((sample_limit c).frequently (hs n).frequently)
    have e : g n z=f z*(Q n).eval z := eq ⟨hidx z,hz⟩
    have nq : (Q n).eval z≠0 := by
      intro root
      exact hn n z (hidx z) root (by simp [e,root])
    change g n z/(Q n).eval z=f z
    exact (div_eq_iff nq).mpr e

end DiskInterpolation

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R3.H2 :=
  DiskInterpolation.continuation

