import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R2_H2_R1

/-! # Mesh subadditivity and square-length Cesàro interpolation

Use the finite-support results of @minimumnz and @Cameron-Lyons. Internal
endpoints can occur in both adjacent closed cells, so counts are subadditive.
-/
open MontgomeryPairCorrelationConjecture Filter Finset
open OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R2
open scoped Interval
namespace MontgomeryMesh

private lemma squares (u : ℕ → ℝ) (hu : ∀ i, 0≤u i) (J : ℝ) (hJ : 0≤J)
    (hs : ∀ V : ℝ, J<V → ∀ᶠ k : ℕ in atTop,
      ((k^2:ℕ):ℝ)⁻¹ * (∑ i ∈ range (k^2),u i) < V)
    (U : ℝ) (hU : J<U) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)⁻¹*(∑ i ∈ range n,u i) < U := by
  let V := (J+U)/2
  have jv : J<V := by dsimp [V]; linarith
  have vu : V<U := by dsimp [V]; linarith
  have vp := hJ.trans_lt jv
  obtain ⟨K,hK⟩ := exists_nat_gt (3*V/(U-V))
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hs V jv)
  let M := max (K+1) (L+1)
  filter_upwards [eventually_ge_atTop (M^2)] with n hn
  let s := n.sqrt
  have Ms : M ≤ s := Nat.le_sqrt'.mpr hn
  have Ks : K<s := by dsimp [M] at Ms; omega
  have Ls : L ≤ s+1 := by dsimp [M] at Ms; omega
  have ns : n < (s+1)^2 := Nat.lt_succ_sqrt' n
  have sn : (s:ℝ)^2 ≤ n := by exact_mod_cast (Nat.le_sqrt'.mp (le_refl n.sqrt))
  have s1 : 1≤(s:ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have np : 0 < (n:ℝ) := by nlinarith
  have margin : 3*V < (U-V)*s := by
    have := (div_lt_iff₀ (sub_pos.mpr vu)).mp (hK.trans (Nat.cast_lt.mpr Ks))
    linarith
  have top := hL (s+1) Ls
  rw [inv_mul_eq_div, div_lt_iff₀ (by positivity : 0 < (((s+1)^2 : ℕ):ℝ))] at top
  rw [inv_mul_eq_div,div_lt_iff₀ np]
  have mono := Finset.sum_le_sum_of_subset_of_nonneg (s:=range n)
    (t:=range ((s+1)^2)) (Finset.range_mono ns.le) (fun i _ _ => hu i)
  apply lt_of_le_of_lt mono
  apply lt_of_lt_of_le top
  push_cast
  have A := mul_le_mul_of_nonneg_right sn (le_of_lt (vp.trans vu))
  nlinarith [mul_le_mul_of_nonneg_right margin.le (le_trans (by norm_num) s1),
    mul_nonneg (sub_nonneg.mpr s1) vp.le]

private def zone (T y a b : ℝ) : Set ℂ := {s | s.re=1/2 ∧ s.im∈Set.Ioc 0 T ∧
  2*Real.pi*a/Real.log T ≤ s.im-y ∧ s.im-y ≤ 2*Real.pi*b/Real.log T}

private lemma boundedZone (T y a b : ℝ) : Bornology.IsBounded (zone T y a b) :=
  (criticalStrip_isBounded T).subset (fun _ h => ⟨h.1,h.2.1⟩)

private lemma splitZero (T y a b c : ℝ) :
    Complex.zeroCountOn riemannZeta (zone T y a c) ≤
      Complex.zeroCountOn riemannZeta (zone T y a b) +
      Complex.zeroCountOn riemannZeta (zone T y b c) := by
  let Z := zone T y a c
  let L := Z ∩ zone T y a b
  let R := Z \ L
  have lz : L⊆Z := Set.inter_subset_left
  have lsub : L⊆zone T y a b := Set.inter_subset_right
  have rsub : R⊆zone T y b c := by
    rintro z ⟨hz,hnot⟩
    refine ⟨hz.1,hz.2.1,?_,hz.2.2.2⟩
    by_contra! small
    exact hnot ⟨hz,hz.1,hz.2.1,hz.2.2.1,small.le⟩
  have hfL := finite_support_analyticOrder_riemannZeta ((boundedZone T y a b).subset lsub)
  have hfR := finite_support_analyticOrder_riemannZeta ((boundedZone T y b c).subset rsub)
  have sum : Complex.zeroCountOn riemannZeta Z =
      Complex.zeroCountOn riemannZeta L + Complex.zeroCountOn riemannZeta R := by
    unfold Complex.zeroCountOn
    conv_lhs => rw [← Set.union_sdiff_cancel lz]
    exact finsum_mem_union' disjoint_sdiff_self_right hfL hfR
  rw [show zone T y a c = Z from rfl,sum]
  exact Nat.add_le_add (zeroCountOn_riemannZeta_mono lsub (boundedZone ..))
    (zeroCountOn_riemannZeta_mono rsub (boundedZone ..))

private lemma splitCount (T a b c : ℝ) :
    zetaPairCorrelationCount T a c ≤ zetaPairCorrelationCount T a b + zetaPairCorrelationCount T b c := by
  let g := fun a b y => Complex.zeroCountOn riemannZeta (zone T y a b)
  have h := finsum_ordinate_le (T:=T) (g₁:=g a c) (g₂:=fun y => g a b y+g b c y)
    (fun y _ => splitZero T y a b c)
  simp_rw [Nat.mul_add] at h
  rw [finsum_mem_add_distrib' (finite_mul_ordinate_support T (g a b))
    (finite_mul_ordinate_support T (g b c))] at h
  exact h

private lemma monoCount (T a b c d : ℝ) (hlog : 0≤Real.log T) (ca : c≤a) (bd : b≤d) :
    zetaPairCorrelationCount T a b ≤ zetaPairCorrelationCount T c d := by
  unfold zetaPairCorrelationCount
  apply finsum_ordinate_le
  intro y _
  apply zeroCountOn_riemannZeta_mono _ (boundedZone T y c d)
  rintro z ⟨hr,hi,lo,up⟩
  refine ⟨hr,hi,le_trans ?_ lo,le_trans up ?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ca (by positivity)) hlog
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bd (by positivity)) hlog


private noncomputable abbrev entry (i : ℕ) (a b : ℝ) :=
  (zetaPairCorrelationCount i a b : ℝ) / ((i:ℝ)/(2*Real.pi)*Real.log i)

private lemma logNat (i : ℕ) : 0≤Real.log (i:ℝ) := by
  cases i with
  | zero => simp
  | succ i => exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le i))

private lemma splitEntry (i : ℕ) (a b c : ℝ) : entry i a c ≤ entry i a b + entry i b c := by
  unfold entry
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by positivity) (logNat i))
  exact_mod_cast splitCount i a b c

private lemma gridRow (i l h : ℕ) (g : ℕ → ℝ) (lh : l<h) :
    entry i (g l) (g h) ≤ ∑ j ∈ Ico l h, entry i (g j) (g (j+1)) := by
  induction h,lh using Nat.le_induction with
  | base => simp
  | succ h lh ih =>
    rw [sum_Ico_succ_top (by omega)]
    exact (splitEntry i (g l) (g h) (g (h+1))).trans (add_le_add ih le_rfl)

private lemma gapBound {a b : ℝ} (ab : a≤b) : (∫ x in a..b, guePairKernel x) ≤ b-a := by
  have h := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) ab
    (guePairKernel_continuous.intervalIntegrable _ _) (f:=guePairKernel) (g:=fun _ : ℝ => (1:ℝ))
    intervalIntegrable_const (fun x _ => (guePairKernel_even_and_mem_Icc x).2.2)
  simpa using h

private lemma mesh (a b ε : ℝ) (ha : 0<a) (ab : a<b) (he : 0<ε) :
    ∃ m l h : ℕ, 0 < m ∧ 0 < l ∧ l<h ∧ 2/(m:ℝ)<ε ∧
    (∀ n : ℕ, (n:ℝ)⁻¹*(∑ i ∈ range n,entry i a b) ≤
      ∑ j ∈ Ico l h,(n:ℝ)⁻¹*(∑ i ∈ range n,entry i ((j:ℝ)/m) (((j:ℝ)+1)/m))) ∧
    (∑ j ∈ Ico l h,∫ x in (j:ℝ)/m..((j:ℝ)+1)/m, guePairKernel x) ≤
      (∫ x in a..b,guePairKernel x)+2/(m:ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (2/ε) (1/a))
  have mpos : 0 < (m:ℝ) := (div_pos (by norm_num) he).trans ((le_max_left _ _).trans_lt hm)
  have m2 := (div_lt_iff₀ he).mp ((le_max_left _ _).trans_lt hm)
  have m1 := (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hm)
  let l := ⌊a*m⌋₊
  let h := ⌊b*m⌋₊+1
  let g := fun j : ℕ => (j:ℝ)/m
  have lpos : 0<l := Nat.le_floor (by push_cast; nlinarith)
  have lg : g l ≤ a := (div_le_iff₀ mpos).mpr (Nat.floor_le (by positivity))
  have gu : b ≤ g h := by
    apply (le_div_iff₀ mpos).mpr
    dsimp [h]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have lhs : a*m < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have rhs : (h:ℝ) ≤ b*m+1 := by
    dsimp [h]
    push_cast
    linarith [Nat.floor_le (mul_nonneg (ha.trans ab).le mpos.le)]
  have lh : l<h := by
    have ht := (lt_of_le_of_lt lg (ab.trans_le gu))
    dsimp [g] at ht
    exact_mod_cast ((div_lt_div_iff_of_pos_right mpos).mp ht)
  refine ⟨m,l,h,by exact_mod_cast mpos,lpos,lh,(div_lt_iff₀ mpos).mpr (by linarith),?_,?_⟩
  · intro n
    have row (i : ℕ) : entry i a b ≤ ∑ j ∈ Ico l h,entry i (g j) (g (j+1)) := by
      refine le_trans ?_ (gridRow i l h g lh)
      apply div_le_div_of_nonneg_right _ (mul_nonneg (by positivity) (logNat i))
      exact_mod_cast monoCount i a b (g l) (g h) (logNat i) lg gu
    simp_rw [←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    simpa [g] using row i
  · have intg := fun x y : ℝ => guePairKernel_continuous.intervalIntegrable
      (μ:=MeasureTheory.volume) x y
    have eq := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a:=g) lh.le (fun j _ => intg (g j) (g (j+1)))
    have all := intervalIntegral.integral_add_adjacent_intervals
      (intg (g l) a) (intg a b)
    have all' := intervalIntegral.integral_add_adjacent_intervals
      (intg (g l) b) (intg b (g h))
    have excess : (g h-b)+(a-g l) ≤ 2/(m:ℝ) := by
      dsimp [g]; field_simp
      nlinarith
    have cost : (∫x in g l..g h,guePairKernel x) ≤ (∫x in a..b,guePairKernel x)+2/(m:ℝ) := by
      linarith [gapBound lg,gapBound gu]
    rw [←eq] at cost
    simpa [g] using cost

end MontgomeryMesh

theorem OMA.solution : OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R2_H2_R1.H2 := by
  exact ⟨MontgomeryMesh.squares,MontgomeryMesh.mesh⟩
