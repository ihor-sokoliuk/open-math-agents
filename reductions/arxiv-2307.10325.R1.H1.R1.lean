import OMAReductions.R_arxiv_2307_10325_R1
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# De-Poissonization of the unit-ball cost

Credit: @ihor-sokoliuk

Mariani and Trevisan, Theorem 1.1 and Appendix B (especially (B.8)),
https://arxiv.org/pdf/2307.10325 . We use exponential tilting to pass
from a Poisson average of the per-path costs to a fixed sample size.
-/

namespace OMA.R_arxiv_2307_10325_R1_H1_R1
open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped Topology

/-- An exponential change of intensity controls the unfavourable tail
pointwise by a multiple of the probability at the central intensity. -/
theorem poisson_tilt (n k : ℕ) {a : ℝ} (ha : 0 < a) (h : a^k ≤ a^n) :
    Real.exp (-(a*n)) * (a*n)^k / k.factorial ≤
      Real.exp (-(a-1-Real.log a)*n) * (Real.exp (-(n:ℝ)) * (n:ℝ)^k / k.factorial) := by
  have he : Real.exp (-(a*n))*a^n =
      Real.exp (-(a-1-Real.log a)*n)*Real.exp (-(n:ℝ)) := by
    have ht : a^n = Real.exp (n*Real.log a) := by rw [Real.exp_nat_mul, Real.exp_log ha]
    rw [ht,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [mul_pow,← mul_assoc]
  calc
    _ ≤ Real.exp (-(a*n))*a^n*(n:ℝ)^k/k.factorial := by gcongr
    _ = _ := by rw [he]; ring

/-- A two-sided quantitative estimate for any nonnegative decreasing
sequence g. The central intensity is n+1 so that g n can be the expected
cost per path for n+1 paths. -/
theorem poisson_compare (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (hm : Antitone g)
    (n : ℕ) {a : ℝ} (ha : 0 < a) :
    let x : ℝ := ↑(n+1)
    let w := fun (t : ℝ) (k : ℕ) => Real.exp (-t) * t^k / k.factorial
    let A := ∑' k : ℕ, w (a*x) k * g k
    let E := Real.exp (-(a-1-Real.log a)*x) * g 0
    (a ≤ 1 → g n ≤ A + E) ∧ (1 ≤ a → A ≤ g n + E) := by
  intro x w A E
  have hx : 0 < x := by dsimp [x]; positivity
  have hw : ∀ t : ℝ, 0 ≤ t → HasSum (w t) 1 := fun t ht =>
    hasSum_one_poissonMeasure ⟨t,ht⟩
  have hpos (t : ℝ) (ht : 0 ≤ t) (k : ℕ) : 0 ≤ w t k := by dsimp [w]; positivity
  have hw' := hw (a*x) (mul_pos ha hx).le
  have hpos' := hpos (a*x) (mul_pos ha hx).le
  have hs : HasSum (fun k => w (a*x) k * g k) A := by
    apply Summable.hasSum
    exact Summable.of_nonneg_of_le (fun k => mul_nonneg (hpos' k) (hg k))
      (fun k => mul_le_mul_of_nonneg_left (hm (Nat.zero_le k)) (hpos' k))
      (hw'.mul_right (g 0)).summable
  have hg' : HasSum (fun k => w (a*x) k * g n) (g n) := by
    simpa using hw'.mul_right (g n)
  have hE : HasSum (fun k => w x k * E) E := by
    simpa using (hw x hx.le).mul_right E
  have hE0 (k : ℕ) : 0 ≤ w x k * E :=
    mul_nonneg (hpos x hx.le k) (mul_nonneg (Real.exp_pos _).le (hg 0))
  have tail (k j : ℕ) (hh : a^k ≤ a^(n+1)) : w (a*x) k * g j ≤ w x k * E := by
    calc
      _ ≤ (Real.exp (-(a-1-Real.log a)*x)*w x k) * g 0 :=
        mul_le_mul (poisson_tilt (n+1) k ha hh) (hm (Nat.zero_le j)) (hg j)
          (mul_nonneg (Real.exp_pos _).le (hpos x hx.le k))
      _ = _ := by dsimp [E]; ring
  constructor
  · intro h
    refine hasSum_le ?_ hg' (hs.add hE)
    intro k
    rcases le_or_gt k n with hkn|hkn
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hm hkn) (hpos' k)) (hE0 k)
    exact le_add_of_nonneg_of_le (mul_nonneg (hpos' k) (hg k))
      (tail k n (pow_le_pow_of_le_one ha.le h hkn))
  intro h
  refine hasSum_le ?_ hs (hg'.add hE)
  intro k
  rcases le_or_gt n k with hnk|hnk
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hm hnk) (hpos' k)) (hE0 k)
  exact le_add_of_nonneg_of_le (mul_nonneg (hpos' k) (hg n))
    (tail k k (pow_le_pow_right₀ h (by omega)))

/-- A Tauberian implication for decreasing sequences. The exponent b is
arbitrary. Only the Poisson mean has a limiting hypothesis. -/
theorem depoissonize (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (hm : Antitone g)
    (b c : ℝ)
    (hlim : Tendsto (fun x : ℝ => x^b *
      ∑' k : ℕ, Real.exp (-x) * x^k / k.factorial * g k) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (↑(n+1) : ℝ)^b * g n) atTop (𝓝 c) := by
  let x := fun n : ℕ => (↑(n+1) : ℝ)
  let A := fun t : ℝ => ∑' k : ℕ, Real.exp (-t) * t^k / k.factorial * g k
  let E := fun (a t : ℝ) => Real.exp (-(a-1-Real.log a)*t) * g 0
  have hx : Tendsto x atTop atTop :=
    (tendsto_add_atTop_iff_nat (f := fun n : ℕ => (n : ℝ)) 1).mpr tendsto_natCast_atTop_atTop
  have hx0 (n) : 0 ≤ x n := by dsimp [x]; positivity
  have hA (a : ℝ) (ha : 0 < a) :
      Tendsto (fun n => x n ^ b * A (a*x n)) atTop (𝓝 (c/a^b)) := by
    refine ((hlim.comp (hx.const_mul_atTop ha)).div_const (a^b)).congr' ?_
    filter_upwards with n
    change (a*x n)^b * A (a*x n) / a^b = _
    rw [Real.mul_rpow ha.le (hx0 n),mul_assoc,mul_div_cancel_left₀ _
      (Real.rpow_pos_of_pos ha b).ne']
  have hE (a : ℝ) (ha : 0 < a) (hne : a ≠ 1) :
      Tendsto (fun n => x n ^ b * E a (x n)) atTop (𝓝 0) := by
    have hpos := sub_pos.mpr (Real.log_lt_sub_one_of_pos ha hne)
    have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b _ hpos).comp hx).mul_const (g 0)
    simpa only [E,Function.comp_def,mul_assoc,zero_mul] using ht
  have hL : Tendsto (fun a : ℝ => c / a^b) (𝓝 1) (𝓝 c) := by
    have hh := Real.continuousAt_rpow_const 1 b (Or.inl one_ne_zero)
    have hh' := (continuousAt_const (y := c)).div hh (by simp)
    simpa [Pi.div_def] using hh'.tendsto
  apply tendsto_order.mpr
  constructor
  · intro y hy
    have hget : ∀ᶠ a : ℝ in 𝓝[>] 1, y < c / a^b ∧ 1 < a := by
      have ht : Tendsto (fun a : ℝ => c / a^b) (𝓝[>] 1) (𝓝 c) :=
        tendsto_nhdsWithin_of_tendsto_nhds hL
      filter_upwards [(tendsto_order.mp ht).1 y hy,self_mem_nhdsWithin] with a h1 h2
      exact ⟨h1,h2⟩
    obtain ⟨a,hay,ha⟩ := hget.exists
    have ha0 := zero_lt_one.trans ha
    have h := (hA a ha0).sub (hE a ha0 ha.ne')
    filter_upwards [(tendsto_order.mp h).1 y (by simpa using hay)] with n hn
    apply hn.trans_le
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hx0 n) b)
    exact sub_le_iff_le_add.mpr ((poisson_compare g hg hm n ha0).2 ha.le)
  intro y hy
  have hget : ∀ᶠ a : ℝ in 𝓝[<] 1, c / a^b < y ∧ 0 < a ∧ a < 1 := by
    have ht : Tendsto (fun a : ℝ => c / a^b) (𝓝[<] 1) (𝓝 c) :=
      tendsto_nhdsWithin_of_tendsto_nhds hL
    have hp : ∀ᶠ a : ℝ in 𝓝[<] 1, 0 < a :=
      (eventually_gt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [(tendsto_order.mp ht).2 y hy,hp,self_mem_nhdsWithin] with a h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨a,hay,ha0,ha⟩ := hget.exists
  have h := (hA a ha0).add (hE a ha0 ha.ne)
  filter_upwards [(tendsto_order.mp h).2 y (by simpa using hay)] with n hn
  apply lt_of_le_of_lt _ hn
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hx0 n) b)
  exact (poisson_compare g hg hm n ha0).1 ha.le

/-- The ball in the statement is given using the Euclidean norm on a
coordinate function space. It has finite, strictly positive volume. -/
theorem ball_volume_pos (d : ℕ) : 0 < (volume (unitBall d)).toReal := by
  have hopen : IsOpen (unitBall d) := by
    exact isOpen_lt (by unfold euclideanNorm; fun_prop) continuous_const
  have hne : (unitBall d).Nonempty := ⟨0,by simp [unitBall,euclideanNorm]⟩
  have hsub : unitBall d ⊆ Set.univ.pi (fun _ : Fin d => Set.Icc (-1:ℝ) 1) := by
    intro x hx j _
    have hx' : Real.sqrt (∑ i : Fin d, (x i)^2) < 1 := hx
    have hsum : 0 ≤ ∑ i : Fin d, (x i)^2 := by positivity
    have hle : (x j)^2 ≤ ∑ i : Fin d, (x i)^2 :=
      Finset.single_le_sum (f := fun i => (x i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    have hlt : (x j)^2 < 1 := by
      nlinarith [Real.sq_sqrt hsum, Real.sqrt_nonneg (∑ i : Fin d, (x i)^2)]
    exact Set.mem_Icc.mpr ⟨by nlinarith,by nlinarith⟩
  have hfin : volume (unitBall d) < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) (isCompact_univ_pi (fun _ => isCompact_Icc)).measure_lt_top
  exact ENNReal.toReal_pos (hopen.measure_pos volume hne).ne' hfin.ne

theorem ball_capacity_pos {d : ℕ} (hd : 3 ≤ d) : 0 < ballCapacity d := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  unfold ballCapacity
  exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos (by linarith))

/-- Nonnegativity follows directly from the infimum and integral
definitions, with no measurability or integrability prerequisites. -/
theorem ball_expected_nonneg {d : ℕ} (p : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (n : ℕ) :
    0 ≤ ∫ ω, uniformCost p (fun x y => euclideanNorm (x-y)) (unitBall d)
      (ballOccupation W Y n ω) ∂P := by
  apply integral_nonneg
  intro ω
  apply Real.sInf_nonneg
  rintro r ⟨π,_,_,rfl⟩
  apply integral_nonneg
  intro z
  exact Real.rpow_nonneg (Real.sqrt_nonneg _) _

/-- The cost for zero paths really is zero in the given real-infimum
definition. The zero coupling supplies the upper bound. -/
theorem ball_expected_zero {d : ℕ} (p : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Motion d Ω) (Y : ℕ → Ω → Vec d) :
    (∫ ω, uniformCost p (fun x y => euclideanNorm (x-y)) (unitBall d)
      (ballOccupation W Y 0 ω) ∂P) = 0 := by
  refine le_antisymm ?_ (ball_expected_nonneg p P W Y 0)
  apply integral_nonpos
  intro ω
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨π,_,_,rfl⟩
    apply integral_nonneg
    intro z
    exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
  exact ⟨0,by simp [ballOccupation],by simp [ballOccupation],by simp⟩

/-- The Poisson transform of a total cost equals the intensity times
the Poisson transform of the per-path cost at one additional path. -/
theorem poisson_shift (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (hz : f 0 = 0)
    (hm : Antitone (fun k : ℕ => f (k+1) / (↑(k+1) : ℝ))) {x : ℝ} (hx : 0 < x) :
    (∑' k : ℕ, Real.exp (-x)*x^k/k.factorial * f k) =
      x * ∑' k : ℕ, Real.exp (-x)*x^k/k.factorial * (f (k+1)/(↑(k+1) : ℝ)) := by
  let w := fun k : ℕ => Real.exp (-x)*x^k/k.factorial
  let g := fun k : ℕ => f (k+1)/(↑(k+1) : ℝ)
  have hw : HasSum w 1 := hasSum_one_poissonMeasure ⟨x,hx.le⟩
  have hp (k) : 0 ≤ w k := by dsimp [w]; positivity
  have hsum : Summable (fun k => w k * g k) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (hp k) (div_nonneg (hf _) (by positivity)))
      (fun k => mul_le_mul_of_nonneg_left (hm (Nat.zero_le k)) (hp k))
      (hw.mul_right (g 0)).summable
  have he (k : ℕ) : w (k+1) * f (k+1) = x * (w k * g k) := by
    unfold w g
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul]
    ring
  have hs : Summable (fun k : ℕ => w (k+1) * f (k+1)) :=
    (hsum.mul_left x).congr (fun k => (he k).symm)
  change (∑' k, w k * f k) = x * ∑' k, w k * g k
  rw [tsum_eq_zero_add' (f := fun k => w k * f k) hs,hz,mul_zero,zero_add,
    ← hsum.tsum_mul_left x]
  exact tsum_congr he

/-- De-Poissonization for total costs, including the cases e = 0 and
e < 0. The positivity assumptions apply to the sample size alone. -/
theorem deterministic_cost (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (hz : f 0 = 0)
    (hm : Antitone (fun k : ℕ => f (k+1) / (↑(k+1) : ℝ))) (e c : ℝ)
    (hlim : Tendsto (fun x : ℝ =>
      (∑' k : ℕ, Real.exp (-x)*x^k/k.factorial * f k) / x^e) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => f n / (n:ℝ)^e) atTop (𝓝 c) := by
  let g := fun k : ℕ => f (k+1)/(↑(k+1) : ℝ)
  have hg (k) : 0 ≤ g k := div_nonneg (hf _) (by positivity)
  have hpo : Tendsto (fun x : ℝ => x^(1-e) *
      ∑' k : ℕ, Real.exp (-x) * x^k / k.factorial * g k) atTop (𝓝 c) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [poisson_shift f hf hz hm hx,Real.rpow_sub hx,Real.rpow_one]
    unfold g
    ring
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine (depoissonize g hg hm (1-e) c hpo).congr' ?_
  filter_upwards with n
  have hn : 0 < (↑(n+1) : ℝ) := by positivity
  rw [Real.rpow_sub hn, Real.rpow_one]
  unfold g
  have hpow := Real.rpow_pos_of_pos hn e
  field_simp

/-- A finite-sample inequality. This is the adjacent case of (B.8),
obtained in the paper by averaging over deleted paths. -/
def H1 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < p →
    (((d = 3 ∨ d = 4) ∧ p < ((d : ℝ) - 2) / 2) ∨ 5 ≤ d) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
      BrownianSample P W Y (ballInitial d) →
      let f := fun k : ℕ => ∫ ω, uniformCost p (fun x y => euclideanNorm (x-y))
        (unitBall d) (ballOccupation W Y k ω) ∂P
      ∀ n : ℕ, f (n+2) * (↑(n+1) : ℝ) ≤ f (n+1) * (↑(n+2) : ℝ)

/-- The positive asymptotic constant for the Poisson mixture, with
intensity in units of expected path count. -/
def H2 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < p →
    (((d = 3 ∨ d = 4) ∧ p < ((d : ℝ) - 2) / 2) ∨ 5 ≤ d) →
    ∃ c : ℝ, 0 < c ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
        BrownianSample P W Y (ballInitial d) →
        let f := fun k : ℕ => ∫ ω, uniformCost p (fun x y => euclideanNorm (x-y))
          (unitBall d) (ballOccupation W Y k ω) ∂P
        Tendsto (fun x : ℝ =>
          (∑' k : ℕ, Real.exp (-x) * x^k / k.factorial * f k) / x ^ exponent d p)
          atTop (𝓝 c)

theorem main : H1 → H2 → OMA.R_arxiv_2307_10325_R1.H1 := by
  intro h1 h2 d p hp hd
  obtain ⟨c,hc,hpoisson⟩ := h2 d p hp hd
  have hd3 : 3 ≤ d := by rcases hd with ⟨h|h,_⟩|h <;> omega
  have hcap := ball_capacity_pos hd3
  have hvol := ball_volume_pos d
  let e := exponent d p
  let C := ballCapacity d ^ e / (volume (unitBall d)).toReal
  have hC : 0 < C := div_pos (Real.rpow_pos_of_pos hcap e) hvol
  refine ⟨c*C,mul_pos hc hC,?_⟩
  intro Ω _ P _ W Y hsample
  let f := fun k : ℕ => ∫ ω, uniformCost p (fun x y => euclideanNorm (x-y))
    (unitBall d) (ballOccupation W Y k ω) ∂P
  have hm : Antitone (fun k : ℕ => f (k+1)/(↑(k+1) : ℝ)) := by
    apply antitone_nat_of_succ_le
    intro n
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (h1 d p hp hd Ω P W Y hsample n)
  have hdet := deterministic_cost f (ball_expected_nonneg p P W Y)
    (ball_expected_zero p P W Y) hm e c (hpoisson Ω P W Y hsample)
  refine (hdet.mul_const C).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  change f n / (n:ℝ)^e * C = f n / (((n:ℝ)/ballCapacity d)^e * (volume (unitBall d)).toReal)
  rw [Real.div_rpow hn'.le hcap.le]
  unfold C
  have hcap' := Real.rpow_pos_of_pos hcap e
  have hn'' := Real.rpow_pos_of_pos hn' e
  field_simp

end OMA.R_arxiv_2307_10325_R1_H1_R1
