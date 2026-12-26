import OMAReductions.R_Erdos417_erdos_417_parts_i_R1

-- Credit: @ihor-sokoliuk
/-!
# Erdős 417(i), regular variation from two integer cutoff tests

The definition of V, its finiteness and positivity follow the parent
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos417.erdos_417.parts.i.R1.lean
In particular, zero is included in the totient range. For integer q > 0
the cutoff x/q can be replaced exactly by floor(x)/q.
-/

namespace OMA.R_Erdos417_erdos_417_parts_i_R1_H1_R1

open Set Filter
open scoped Topology

/-- Two scales suffice for uniform convergence on each bounded interval,
including the zero endpoint. -/
def H1 : Prop :=
  ∀ V : ℝ → ℝ, Monotone V → (∀ x : ℝ, 0 ≤ x → 0 < V x) →
    Tendsto (fun x => V (x/2) / V x) atTop (𝓝 (1/2)) →
    Tendsto (fun x => V (x/3) / V x) atTop (𝓝 (1/3)) →
    ∀ B ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
      ∀ t ∈ Icc (0 : ℝ) B, |V (t*x) / V x - t| < ε

/-- The half-scale limit, only at integer cutoffs. -/
def H2 : Prop :=
  let V (x : ℝ) := ({k : ℕ | k ∈ range Nat.totient ∧ (k : ℝ) ≤ x}.ncard : ℝ)
  Tendsto (fun n : ℕ => V ((n:ℝ)/2) / V n) atTop (𝓝 (1/2))

/-- The third-scale limit, only at integer cutoffs. -/
def H3 : Prop :=
  let V (x : ℝ) := ({k : ℕ | k ∈ range Nat.totient ∧ (k : ℝ) ≤ x}.ncard : ℝ)
  Tendsto (fun n : ℕ => V ((n:ℝ)/3) / V n) atTop (𝓝 (1/3))

/-- For a monotone family, convergence at the positive grid points
suffices. The small leftmost interval needs just a lower bound of zero. -/
theorem uniform_grid (f : ℝ → ℝ → ℝ)
    (hp : ∀ᶠ x in atTop, Monotone (f x) ∧ 0 ≤ f x 0)
    (ht : ∀ t : ℝ, 0 < t → Tendsto (fun x => f x t) atTop (𝓝 t))
    (B ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x in atTop, ∀ t ∈ Icc (0 : ℝ) B, |f x t - t| < ε := by
  let δ := ε/3
  have hd : 0 < δ := by unfold δ; positivity
  let I := Icc 1 (⌊B/δ⌋₊+1)
  have grid : ∀ᶠ x in atTop, ∀ i ∈ I, |f x (i*δ) - i*δ| < δ := by
    apply (eventually_all_finite (finite_Icc _ _)).mpr
    intro i hi
    have hi' : 0 < i := hi.1
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (ht (i*δ) (by positivity)) δ hd
  filter_upwards [hp,grid] with x hx hg
  intro t ht'
  let i := ⌊t/δ⌋₊
  have ub : i ≤ ⌊B/δ⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right ht'.2 hd.le)
  have hil : i*δ ≤ t := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg ht'.1 hd.le))
  have hiu : t < ((i:ℝ)+1)*δ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (t/δ))
  rw [abs_lt]
  constructor
  · by_cases hi : i = 0
    · rw [hi, Nat.cast_zero] at hiu
      have := hx.2.trans (hx.1 ht'.1)
      unfold δ at hiu
      linarith
    have h := (abs_lt.mp (hg i (show 1 ≤ i ∧ i ≤ ⌊B/δ⌋₊+1 by omega))).1
    have := hx.1 hil
    unfold δ at *
    linarith
  · have h := (abs_lt.mp (hg (i+1) (show 1 ≤ i+1 ∧ i+1 ≤ ⌊B/δ⌋₊+1 by omega))).2
    push_cast at h
    have := hx.1 hiu.le
    unfold δ at *
    linarith

/-- Monotonicity turns density on the log scale into all positive
dilations. The intermediate logarithms are closed under addition
and negation by multiplying and inverting the corresponding ratios. -/
theorem all_scales (dense : Dense
      (AddSubgroup.closure ({Real.log 2, Real.log 3} : Set ℝ) : Set ℝ))
    (V : ℝ → ℝ) (mono : Monotone V) (pos : ∀ x : ℝ, 0 ≤ x → 0 < V x)
    (half : Tendsto (fun x => V (x/2) / V x) atTop (𝓝 (1/2)))
    (third : Tendsto (fun x => V (x/3) / V x) atTop (𝓝 (1/3))) :
    ∀ t : ℝ, 0 < t → Tendsto (fun x => V (t*x) / V x) atTop (𝓝 t) := by
  have shift (s : ℝ) : Tendsto (fun x => Real.exp s * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (Real.exp_pos s)).mpr tendsto_id
  let S : AddSubgroup ℝ := {
    carrier := {s | Tendsto (fun x => V (Real.exp s*x) / V x) atTop (𝓝 (Real.exp s))}
    zero_mem' := by
      simp only [mem_ofPred_eq, Real.exp_zero, one_mul]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      exact (div_self (pos x hx).ne').symm
    add_mem' := by
      intro a b ha hb
      simp only [mem_ofPred_eq] at ha hb ⊢
      rw [Real.exp_add]
      refine ((ha.comp (shift b)).mul hb).congr' ?_
      filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      have h := (pos _ (mul_nonneg (Real.exp_pos b).le hx)).ne'
      simp only [Function.comp_apply, mul_assoc]
      exact div_mul_div_cancel₀ h
    neg_mem' := by
      intro a ha
      simp only [mem_ofPred_eq] at ha ⊢
      have h := (ha.comp (shift (-a))).inv₀ (Real.exp_pos a).ne'
      rw [← Real.exp_neg] at h
      refine h.congr' (Eventually.of_forall fun x => ?_)
      simp only [Function.comp_apply, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_mul, inv_div]
  }
  have inS (a : ℝ) (ha : 0 < a)
      (h : Tendsto (fun x => V (x/a) / V x) atTop (𝓝 (1/a))) : Real.log a ∈ S := by
    rw [← neg_neg (Real.log a)]
    apply S.neg_mem
    change Tendsto (fun x => V (Real.exp (-Real.log a)*x) / V x)
      atTop (𝓝 (Real.exp (-Real.log a)))
    simpa only [Real.exp_neg, Real.exp_log ha, inv_mul_eq_div, one_div] using h
  have sub : AddSubgroup.closure ({Real.log 2, Real.log 3} : Set ℝ) ≤ S := by
    rw [AddSubgroup.closure_le]
    exact (pair_subset_iff.mpr
      ⟨inS 2 (by norm_num) half, inS 3 (by norm_num) third⟩)
  have good (s : ℝ) (hs : s ∈ S) :
      Tendsto (fun x => V (Real.exp s*x) / V x) atTop (𝓝 (Real.exp s)) := hs
  intro t ht
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b,hb,hbt⟩ := exists_between (max_lt ha ht)
    have hb0 : 0 < b := lt_of_le_of_lt (le_max_right a 0) hb
    obtain ⟨s,hs,hl,hu⟩ := dense.exists_between (Real.log_lt_log hb0 hbt)
    have hl' := (lt_of_le_of_lt (le_max_left a 0) hb).trans ((Real.log_lt_iff_lt_exp hb0).mp hl)
    have hu' := (Real.lt_log_iff_exp_lt ht).mp hu
    filter_upwards [(tendsto_order.mp (good s (sub hs))).1 a hl',
      eventually_ge_atTop (0:ℝ)] with x h hx
    exact lt_of_lt_of_le h
      (div_le_div_of_nonneg_right (mono (mul_le_mul_of_nonneg_right hu'.le hx)) (pos x hx).le)
  · intro a ha
    obtain ⟨s,hs,hl,hu⟩ := dense.exists_between (Real.log_lt_log ht ha)
    have hl' := (Real.log_lt_iff_lt_exp ht).mp hl
    have hu' := (Real.lt_log_iff_exp_lt (ht.trans ha)).mp hu
    filter_upwards [(tendsto_order.mp (good s (sub hs))).2 a hu',
      eventually_ge_atTop (0:ℝ)] with x h hx
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_right (mono (mul_le_mul_of_nonneg_right hl'.le hx)) (pos x hx).le) h

/-- The original regular variation claim is equivalent to the two
integer tests. Each test is constant on the unit intervals [n,n+1). -/
theorem criterion (transfer : H1) :
    OMA.R_Erdos417_erdos_417_parts_i_R1.H1 ↔ H2 ∧ H3 := by
  let V (x : ℝ) := ({k : ℕ | k ∈ range Nat.totient ∧ (k : ℝ) ≤ x}.ncard : ℝ)
  have finite (x : ℝ) : {k : ℕ | k ∈ range Nat.totient ∧ (k : ℝ) ≤ x}.Finite :=
    (finite_Iic ⌊x⌋₊).subset fun _ h => Nat.le_floor h.2
  have mono : Monotone V := by
    intro x y h
    exact Nat.cast_le.mpr (ncard_le_ncard (fun _ hk => ⟨hk.1, hk.2.trans h⟩) (finite y))
  have pos (x : ℝ) (hx : 0 ≤ x) : 0 < V x := by
    unfold V
    exact Nat.cast_pos.mpr ((ncard_pos (finite x)).mpr
      ⟨Nat.totient 0, ⟨0,rfl⟩, by simpa using hx⟩)
  have floor_eq (q : ℕ) (hq : 0 < q) (x : ℝ) (hx : 0 ≤ x) :
      V (x/q) = V ((⌊x⌋₊:ℝ)/q) := by
    have hp : (0:ℝ) < q := by positivity
    unfold V
    congr 2
    ext k
    simp only [mem_ofPred_eq, le_div_iff₀ hp, ← Nat.cast_mul, Nat.cast_le,
      Nat.le_floor_iff hx]
  have lift (q : ℕ) (hq : 0 < q)
      (h : Tendsto (fun n : ℕ => V ((n:ℝ)/q) / V n) atTop (𝓝 (1/q))) :
      Tendsto (fun x : ℝ => V (x/q) / V x) atTop (𝓝 (1/q)) := by
    refine (h.comp (tendsto_nat_floor_atTop (α := ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    have h1 : V x = V ⌊x⌋₊ := by simpa using floor_eq 1 (by decide) x hx
    exact congrArg₂ (· / ·) (floor_eq q hq x hx).symm h1.symm
  change (∀ t ∈ Ioc (0:ℝ) 1, Tendsto (fun x => V (t*x) / V x) atTop (𝓝 t)) ↔
    Tendsto (fun n : ℕ => V ((n:ℝ)/2) / V n) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n : ℕ => V ((n:ℝ)/3) / V n) atTop (𝓝 (1/3))
  constructor
  · intro h
    have restrict (q : ℝ) (hq : 1/q ∈ Ioc (0:ℝ) 1) :
        Tendsto (fun n : ℕ => V ((n:ℝ)/q) / V n) atTop (𝓝 (1/q)) := by
      simpa only [Function.comp_def, one_div, inv_mul_eq_div] using
        (h _ hq).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    exact ⟨restrict 2 (by norm_num), restrict 3 (by norm_num)⟩
  · rintro ⟨h2,h3⟩ t ht
    have l2 : Tendsto (fun x => V (x/2) / V x) atTop (𝓝 (1/2)) := by
      simpa using lift 2 (by decide) (by simpa using h2)
    have l3 : Tendsto (fun x => V (x/3) / V x) atTop (𝓝 (1/3)) := by
      simpa using lift 3 (by decide) (by simpa using h3)
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [transfer V mono pos l2 l3 1 ε he] with x h
    rw [Real.dist_eq]
    exact h t ⟨ht.1.le,ht.2⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos417_erdos_417_parts_i_R1.H1 := by
  intro transfer h2 h3
  exact (criterion transfer).mpr ⟨h2,h3⟩

end OMA.R_Erdos417_erdos_417_parts_i_R1_H1_R1
