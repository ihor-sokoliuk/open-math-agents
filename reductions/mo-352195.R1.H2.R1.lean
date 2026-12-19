import OMAReductions.R_mo_352195_R1

/-!
A dyadic block criterion for density one half. Fixed-scale second moments
need only converge. At arbitrarily large scales we ask for a positive fraction
of the second moment to be visible in contrasts between adjacent blocks.
-/

namespace OMA.R_mo_352195_R1_H2_R1
open Filter Topology Finset

lemma split_pairs (g : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (2*N), g i = ∑ i ∈ range N, (g (2*i) + g (2*i+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*N.succ = 2*N+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

/-- Exact decomposition into the energy of the coarser blocks and the
squared differences between their two halves. -/
lemma decomposition (F : ℕ → ℝ) (w N : ℕ) :
    let B (i : ℕ) := F ((i+1)*w) - F (i*w)
    let C (i : ℕ) := F ((i+1)*(2*w)) - F (i*(2*w))
    (∑ i ∈ range N, C i ^ 2) + (∑ i ∈ range N, (B (2*i) - B (2*i+1)) ^ 2) =
      2 * ∑ i ∈ range (2*N), B i ^ 2 := by
  intro B C
  rw [split_pairs, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  have h : C i = B (2*i) + B (2*i+1) := by
    dsimp only [C,B]
    rw [show (i+1)*(2*w) = (2*i+1+1)*w by ring, show i*(2*w) = 2*i*w by ring]
    ring
  rw [h]
  ring

lemma normalized {E J T d W N : ℝ} (he : T + J = 2*E) (hj : d*E ≤ J)
    (hw : 0 < W) (hn : 0 < N) :
    T / (N * (2*W)^2) ≤ (1-d/2) * (E / ((2*N)*W^2)) := by
  field_simp
  nlinarith

/-- Infinitely many strict proportional drops force the limiting
normalized second moments to tend to zero. -/
lemma decay {A : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {d : ℝ} (hd : 0 < d)
    (lim : ∀ h, Tendsto (A h) atTop (𝓝 (L h))) (nonneg : ∀ h N, 0 ≤ A h N)
    (step : ∀ h, ∀ᶠ N in atTop, A (h+1) N ≤ A h (2*N))
    (drop : ∃ᶠ h in atTop, ∃ᶠ N in atTop, A (h+1) N ≤ (1-d/2)*A h (2*N)) :
    Tendsto L atTop (𝓝 0) := by
  have dbl : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide)) tendsto_id
  have pos (h : ℕ) : 0 ≤ L h :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (lim h) (Eventually.of_forall (nonneg h))
  have ant : Antitone L := by
    apply antitone_nat_of_succ_le
    intro h
    exact le_of_tendsto_of_tendsto (lim (h+1)) ((lim h).comp dbl) (step h)
  have bd : BddBelow (Set.range L) := ⟨0,by rintro _ ⟨h,rfl⟩; exact pos h⟩
  have tt := tendsto_atTop_ciInf ant bd
  have oft : ∃ᶠ h in atTop, L (h+1) ≤ (1-d/2)*L h := by
    refine drop.mono (fun h hh => ?_)
    exact le_of_tendsto_of_tendsto_of_frequently (lim (h+1))
      (tendsto_const_nhds.mul ((lim h).comp dbl)) hh
  have low : 0 ≤ iInf L := le_ciInf pos
  have hi : iInf L ≤ (1-d/2)*iInf L :=
    le_of_tendsto_of_tendsto_of_frequently (tt.comp (tendsto_add_atTop_nat 1))
      (tendsto_const_nhds.mul tt) oft
  have hz : iInf L = 0 := by
    by_contra h
    have := mul_pos hd (lt_of_le_of_ne low (Ne.symm h))
    nlinarith
  rwa [hz] at tt

/-- The discrepancy of any set of positive integers changes by at most
the length of the interval added. -/
lemma increment (S : Set ℕ) (M N : ℕ) (hm : M ≤ N) :
    let F (n : ℕ) : ℝ := 2 * (S ∩ Set.Icc 1 n).ncard - n
    |F N - F M| ≤ (N : ℝ) - M := by
  intro F
  have small : S ∩ Set.Icc 1 M ⊆ S ∩ Set.Icc 1 N :=
    fun _ h => ⟨h.1,h.2.1,h.2.2.trans hm⟩
  have big : S ∩ Set.Icc 1 N ⊆ (S ∩ Set.Icc 1 M) ∪ Set.Ioc M N := by
    intro x hx
    rcases le_or_gt x M with h|h
    · exact Or.inl ⟨hx.1,hx.2.1,h⟩
    · exact Or.inr ⟨h,hx.2.2⟩
  have size : (Set.Ioc M N).ncard = N-M := by
    simpa only [Finset.coe_Ioc,Nat.card_Ioc] using Set.ncard_coe_finset (Ioc M N)
  have hlo : ((S ∩ Set.Icc 1 M).ncard : ℝ) ≤ (S ∩ Set.Icc 1 N).ncard := by
    exact_mod_cast Set.ncard_le_ncard small
  have hhi : ((S ∩ Set.Icc 1 N).ncard : ℝ) ≤
      (S ∩ Set.Icc 1 M).ncard + ((N-M : ℕ) : ℝ) := by
    have hh := (Set.ncard_le_ncard big).trans (Set.ncard_union_le _ _)
    rw [size] at hh
    exact_mod_cast hh
  rw [Nat.cast_sub hm] at hhi
  dsimp only [F]
  rw [abs_le]
  constructor <;> linarith

lemma prefix_sq (F : ℕ → ℝ) (h0 : F 0 = 0) (w M : ℕ) :
    F (M*w)^2 ≤ (M : ℝ) * ∑ i ∈ range M, (F ((i+1)*w)-F (i*w))^2 := by
  let B (i : ℕ) := F ((i+1)*w) - F (i*w)
  have tel : (∑ i ∈ range M, B i) = F (M*w) := by
    induction M with
    | zero => simp [h0]
    | succ M ih =>
      rw [sum_range_succ,ih]
      dsimp only [B]
      ring
  have h : (∑ i ∈ range M, B i)^2 ≤ ((range M).card : ℝ) * ∑ i ∈ range M, B i ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [tel, card_range] at h
  exact h

/-- A fixed width with sufficiently small normalized second moment
controls every long prefix, including its final incomplete block. -/
lemma prefix_bound (F : ℕ → ℝ) (h0 : F 0 = 0)
    (inc : ∀ M N : ℕ, M ≤ N → |F N - F M| ≤ (N : ℝ) - M)
    (w K : ℕ) (hw : 0 < w) (hk : 0 < K)
    (small : ∀ᶠ M : ℕ in atTop,
      (∑ i ∈ range M, (F ((i+1)*w) - F (i*w))^2) / ((M : ℝ)*(w:ℝ)^2) < 1/(K:ℝ)^2) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (K:ℝ) * |F N| < 2*N := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp small
  refine ⟨(m+1+K)*w,?_⟩
  intro N hN
  let M := N/w
  have hM : m+1+K ≤ M := (Nat.le_div_iff_mul_le hw).mpr hN
  have pos : 0 < M := by omega
  let E := ∑ i ∈ range M, (F ((i+1)*w) - F (i*w))^2
  have he : E * (K:ℝ)^2 < (M:ℝ) * (w:ℝ)^2 := by
    have hl := (div_lt_div_iff₀ (by positivity : 0 < (M:ℝ)*(w:ℝ)^2)
      (by positivity : 0 < (K:ℝ)^2)).mp (hm M (by omega))
    rw [one_mul] at hl
    exact hl
  have hs : ((K:ℝ)*|F (M*w)|)^2 < ((M*w:ℕ):ℝ)^2 := by
    rw [mul_pow,sq_abs,Nat.cast_mul]
    calc
      _ ≤ (K:ℝ)^2 * ((M:ℝ)*E) :=
        mul_le_mul_of_nonneg_left (prefix_sq F h0 w M) (sq_nonneg _)
      _ = (M:ℝ) * (E*(K:ℝ)^2) := by ring
      _ < (M:ℝ) * ((M:ℝ)*(w:ℝ)^2) := mul_lt_mul_of_pos_left he (by positivity)
      _ = _ := by ring
  have hmain : (K:ℝ)*|F (M*w)| < ((M*w:ℕ):ℝ) := by
    by_contra! hn
    exact hs.not_ge (pow_le_pow_left₀ (by positivity) hn 2)
  have ml : M*w ≤ N := Nat.div_mul_le_self N w
  have mu : N < M*w+w := Nat.lt_div_mul_add hw
  have kw : K*w ≤ N := (Nat.mul_le_mul_right w (show K ≤ M by omega)).trans ml
  have ht : |F N| ≤ |F (M*w)| + (w:ℝ) := by
    have hh := inc _ _ ml
    have up : (N:ℝ) < ((M*w:ℕ):ℝ) + w := by exact_mod_cast mu
    have h := abs_add_le (F N - F (M*w)) (F (M*w))
    rw [sub_add_cancel] at h
    linarith
  have hml : ((M*w:ℕ):ℝ) ≤ N := by exact_mod_cast ml
  have hkw : (K:ℝ)*w ≤ N := by exact_mod_cast kw
  have hh := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (K:ℝ))
  rw [mul_add] at hh
  linarith

/-- For each fixed dyadic width the mean square of the signed block
densities has a limit. The limit need not be specified. -/
def H1 : Prop :=
  let F (n : ℕ) : ℝ := 2 * (OMA.S_mo_352195.S ∩ Set.Icc 1 n).ncard - n
  let W (h : ℕ) : ℕ := 2^h
  let B (h i : ℕ) := F ((i+1)*W h) - F (i*W h)
  let E (h N : ℕ) := ∑ i ∈ range N, (B h i)^2
  ∀ h : ℕ, ∃ L : ℝ, Tendsto (fun N : ℕ => E h N / ((N : ℝ)*(W h:ℝ)^2)) atTop (𝓝 L)

/-- At arbitrarily large widths a fixed positive fraction of the block
energy is detected by subtracting neighboring blocks, for arbitrarily
late samples at each such width. -/
def H2 : Prop :=
  let F (n : ℕ) : ℝ := 2 * (OMA.S_mo_352195.S ∩ Set.Icc 1 n).ncard - n
  let W (h : ℕ) : ℕ := 2^h
  let B (h i : ℕ) := F ((i+1)*W h) - F (i*W h)
  let E (h N : ℕ) := ∑ i ∈ range N, (B h i)^2
  ∃ d : ℝ, 0 < d ∧ ∃ᶠ h in atTop, ∃ᶠ N in atTop,
    d * E h (2*N) ≤ ∑ i ∈ range N, (B h (2*i) - B h (2*i+1))^2

theorem main : H1 → H2 → OMA.R_mo_352195_R1.H2 := by
  intro h₁ h₂ k
  let F (n : ℕ) : ℝ := 2 * (OMA.S_mo_352195.S ∩ Set.Icc 1 n).ncard - n
  let W (h : ℕ) : ℕ := 2^h
  let B (h i : ℕ) := F ((i+1)*W h) - F (i*W h)
  let E (h N : ℕ) := ∑ i ∈ range N, (B h i)^2
  let J (h N : ℕ) := ∑ i ∈ range N, (B h (2*i) - B h (2*i+1))^2
  let A (h N : ℕ) := E h N / ((N : ℝ)*(W h:ℝ)^2)
  change ∀ h, ∃ L : ℝ, Tendsto (A h) atTop (𝓝 L) at h₁
  change ∃ d : ℝ, 0 < d ∧ ∃ᶠ h in atTop, ∃ᶠ N in atTop, d * E h (2*N) ≤ J h N at h₂
  choose L lim using h₁
  obtain ⟨d,hd,hdrops⟩ := h₂
  have width (h : ℕ) : 0 < W h := pow_pos (by decide) _
  have nonneg (h N : ℕ) : 0 ≤ A h N :=
    div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  have dec (h N : ℕ) (hn : 0 < N) (c : ℝ) (hc : c*E h (2*N) ≤ J h N) :
      A (h+1) N ≤ (1-c/2)*A h (2*N) := by
    have hw : W (h+1) = 2*W h := by simp [W,pow_succ,mul_comm]
    have he : E (h+1) N + J h N = 2 * E h (2*N) := by
      dsimp only [E,J,B]
      rw [hw]
      exact decomposition F (W h) N
    dsimp only [A]
    rw [hw]
    push_cast
    exact normalized he hc (by exact_mod_cast width h) (by exact_mod_cast hn)
  have step (h : ℕ) : ∀ᶠ N in atTop, A (h+1) N ≤ A h (2*N) := by
    filter_upwards [eventually_gt_atTop 0] with N hn
    have hj : 0 ≤ J h N := sum_nonneg (fun _ _ => sq_nonneg _)
    simpa using dec h N hn 0 (by simpa using hj)
  have drop : ∃ᶠ h in atTop, ∃ᶠ N in atTop, A (h+1) N ≤ (1-d/2)*A h (2*N) := by
    refine hdrops.mono (fun h hh => ?_)
    exact (hh.and_eventually (eventually_gt_atTop 0)).mono (fun N hN => dec h N hN.2 d hN.1)
  have zero := decay hd lim nonneg step drop
  have hk : 0 < k+1 := Nat.succ_pos _
  have eps : (0 : ℝ) < 1/((k+1:ℕ):ℝ)^2 := by positivity
  obtain ⟨h,hh⟩ := (zero.eventually (gt_mem_nhds eps)).exists
  have sm : ∀ᶠ N in atTop, A h N < 1/((k+1:ℕ):ℝ)^2 :=
    (lim h).eventually (gt_mem_nhds hh)
  have f0 : F 0 = 0 := by simp [F]
  obtain ⟨n,hn⟩ := prefix_bound F f0 (increment OMA.S_mo_352195.S) (W h) (k+1) (width h) hk sm
  refine ⟨n,fun N hN => ?_⟩
  have h := hn N hN
  dsimp only [F] at h
  rw [one_mul]
  exact_mod_cast h

end OMA.R_mo_352195_R1_H2_R1
