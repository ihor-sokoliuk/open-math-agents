import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R1_H1_R2

-- Credit: @ihor-sokoliuk

/-! # Moving the telescoping corrections from time to level

The earlier jump identity is mentioned in @Deldor14's public note #1251698.
We prove the cutoff identity and resolve a jump of arbitrary size into
separate unit increments at one crossing time. All sums below converge by
positivity and telescoping bounds, without a growth rate for the order. -/

open Filter Finset
open scoped Topology

namespace OMA.InverseLevels

noncomputable def P (n k : ℕ) : ℝ :=
  ∏ i ∈ Icc (n+1) (n+k+1), (i : ℝ)

noncomputable def A (n k : ℕ) : ℝ := (((k : ℝ)+1) * P n k)⁻¹

noncomputable def term (f : ℕ → ℕ) (i : ℕ) : ℝ :=
  (∏ j ∈ Icc (i+2) (i+1+f (i+1)), (j : ℝ))⁻¹

noncomputable def dropAt (h : ℕ → ℕ) (k : ℕ) : ℝ :=
  A (h k) k - A (h k) (k+1)

noncomputable def jump (f : ℕ → ℕ) (i : ℕ) : ℝ :=
  A (i+2) (f (i+1)-2) - A (i+2) (f (i+2)-2)

lemma prod_pos (n k : ℕ) : 0 < P n k := by
  refine Finset.prod_pos fun i hi => ?_
  exact_mod_cast (Nat.succ_pos n).trans_le (mem_Icc.mp hi).1

lemma pos (n k : ℕ) : 0 < A n k := by
  unfold A
  have := prod_pos n k
  positivity

lemma top (n k : ℕ) : P n (k+1) = P n k * ((n : ℝ)+k+2) := by
  unfold P
  rw [show n+(k+1)+1 = (n+k+1)+1 by omega,
    Finset.prod_Icc_succ_top (by omega)]
  push_cast
  ring

lemma bot (n k : ℕ) : P n (k+1) = ((n : ℝ)+1) * P (n+1) k := by
  have e : Icc (n+1) (n+(k+1)+1) = insert (n+1) (Icc (n+1+1) (n+1+k+1)) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  unfold P
  rw [e, prod_insert (by simp)]
  simp

lemma step (n k : ℕ) : A n k - A (n+1) k = (P n (k+1))⁻¹ := by
  have hn := prod_pos n k
  have hm := prod_pos (n+1) k
  have ht := prod_pos n (k+1)
  have l : A n k = ((n : ℝ)+k+2) / (((k : ℝ)+1) * P n (k+1)) := by
    rw [top]
    unfold A
    field_simp
  have r : A (n+1) k = ((n : ℝ)+1) / (((k : ℝ)+1) * P n (k+1)) := by
    rw [bot]
    unfold A
    field_simp
  rw [l, r, ← sub_div]
  field_simp
  ring

lemma anti_level (n : ℕ) : StrictAnti (A n) := by
  apply strictAnti_nat_of_succ_lt
  intro k
  unfold A
  have h := prod_pos n k
  have h' := prod_pos n (k+1)
  apply (inv_lt_inv₀ (by positivity) (by positivity)).mpr
  have hle : P n k ≤ P n (k+1) := by
    rw [top]
    have hnk : (0 : ℝ) ≤ n + (k : ℝ) := by positivity
    exact le_mul_of_one_le_right h.le (by linarith)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (by push_cast; linarith : (k : ℝ)+1 < ((k+1 : ℕ) : ℝ)+1) h)
    (mul_le_mul_of_nonneg_left hle (by positivity))

lemma anti_time (k : ℕ) : StrictAnti (fun n => A n k) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact sub_pos.mp ((step n k).symm ▸ inv_pos.mpr (prod_pos n (k+1)))

lemma start (n : ℕ) : A n 0 = ((n : ℝ)+1)⁻¹ := by
  simp [A, P]

lemma drop_pos (h : ℕ → ℕ) (k : ℕ) : 0 < dropAt h k :=
  sub_pos.mpr (anti_level _ (Nat.lt_succ_self _))

lemma levels_summable {h : ℕ → ℕ} (hh : Monotone h) : Summable (dropAt h) := by
  have bound (K : ℕ) :
      ∑ k ∈ range K, dropAt h k ≤ A (h 0) 0 - A (h K) K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, dropAt]
      have le : A (h (K+1)) (K+1) ≤ A (h K) (K+1) :=
        (anti_time (K+1)).antitone (hh (Nat.le_succ K))
      linarith
  exact summable_of_sum_range_le (fun k => (drop_pos h k).le)
    (fun K => (bound K).trans (sub_le_self _ (pos _ _).le))

lemma jump_nonneg {f : ℕ → ℕ} (hf : Monotone f) (i : ℕ) : 0 ≤ jump f i :=
  sub_nonneg.mpr ((anti_level _).antitone (Nat.sub_le_sub_right (hf (by omega : i+1 ≤ i+2)) 2))

lemma jump_pos_iff {f : ℕ → ℕ} {i : ℕ} (hi : 2 ≤ f (i+1)) :
    0 < jump f i ↔ f (i+1) < f (i+2) := by
  rw [jump, sub_pos, (anti_level _).lt_iff_gt]
  omega

lemma term_pos (f : ℕ → ℕ) (i : ℕ) : 0 < term f i := by
  apply inv_pos.mpr
  refine Finset.prod_pos fun j hj => ?_
  exact_mod_cast (Nat.succ_pos (i+1)).trans_le (mem_Icc.mp hj).1

lemma local_sum {f : ℕ → ℕ} {i : ℕ} (hi : 2 ≤ f (i+1)) :
    term f i + jump f i =
      A (i+1) (f (i+1)-2) - A (i+2) (f (i+2)-2) := by
  have ht : term f i = (P (i+1) (f (i+1)-2+1))⁻¹ := by
    unfold term P
    rw [show i+1+(f (i+1)-2+1)+1 = i+1+f (i+1) by omega]
  rw [ht, ← step, jump]
  ring

lemma tail_zero (f : ℕ → ℕ) (B : ℕ) :
    Tendsto (fun i : ℕ => A (i+B+1) (f (i+B+1)-2)) atTop (𝓝 0) := by
  refine squeeze_zero (fun i => (pos _ _).le) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  intro i
  refine le_trans ((anti_level _).antitone (Nat.zero_le _)) ?_
  rw [start, one_div]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (add_le_add_left (Nat.cast_le.mpr (by omega)) _)

/-- At every cutoff beyond which the order is at least two, the original
tail plus the sparse strict-jump tail sums to the initial potential. -/
lemma tails {f : ℕ → ℕ} {B : ℕ} (hf : Monotone f) (hb : 2 ≤ f (B+1)) :
    Summable (term f) ∧ Summable (jump f) ∧
    Erdos270.series f + (∑' i : ℕ, jump f (i+B)) =
      (∑ i ∈ range B, term f i) + A (B+1) (f (B+1)-2) := by
  let V := fun i : ℕ => A (i+B+1) (f (i+B+1)-2)
  let t := fun i : ℕ => term f (i+B)
  let j := fun i : ℕ => jump f (i+B)
  have nn (i : ℕ) : 0 ≤ t i + j i := add_nonneg (term_pos _ _).le (jump_nonneg hf _)
  have both : HasSum (fun i => t i + j i) (V 0) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg nn _).mpr ?_
    have eq (N : ℕ) : ∑ i ∈ range N, (t i + j i) = V 0 - V N := by
      induction N with
      | zero => simp
      | succ N ih =>
        have e : t N + j N = V N - V (N+1) := by
          have le : 2 ≤ f (N+B+1) := hb.trans (hf (by omega))
          unfold V t j
          rw [local_sum le, show N+1+B+1 = N+B+2 by omega]
        rw [sum_range_succ, ih, e]
        ring
    simp_rw [eq]
    have hv : Tendsto V atTop (𝓝 0) := tail_zero f B
    simpa only [sub_zero] using (tendsto_const_nhds (x := V 0)).sub hv
  have st : Summable t := Summable.of_nonneg_of_le (fun i => (term_pos _ _).le)
    (fun i => le_add_of_nonneg_right (jump_nonneg hf _)) both.summable
  have sj : Summable j := Summable.of_nonneg_of_le (fun i => jump_nonneg hf _)
    (fun i => le_add_of_nonneg_left (term_pos _ _).le) both.summable
  have allT : Summable (term f) := (summable_nat_add_iff B).mp st
  refine ⟨allT, (summable_nat_add_iff B).mp sj, ?_⟩
  have eq := (st.hasSum.add sj.hasSum).unique both
  change (∑' i, term f i) + (∑' i, j i) = _ + _
  rw [← allT.sum_add_tsum_nat_add B, add_assoc]
  change _ + ((∑' i, t i) + (∑' i, j i)) = _
  rw [eq]
  simp [V]

/-- A finite block of levels crossed at the same time has a telescoping cost. -/
lemma run {h : ℕ → ℕ} {n K L : ℕ} (hle : K ≤ L)
    (same : ∀ i, K ≤ i → i < L → h i = n) :
    ∑ i ∈ range L, dropAt h i = (∑ i ∈ range K, dropAt h i) + (A n K - A n L) := by
  induction L, hle using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    rw [sum_range_succ, ih (fun j hj he => same j hj (by omega)), dropAt, same i hi (by omega)]
    ring

lemma finite_levels {f h : ℕ → ℕ} {B : ℕ} (hf : Monotone f)
    (cut : ∀ k n, h k ≤ n ↔ B+1 ≤ n ∧ k+2 < f n) (N : ℕ) :
    ∑ k ∈ range (f (N+B+1)-2), dropAt h k =
      A (B+1) 0 - A (B+1) (f (B+1)-2) + ∑ i ∈ range N, jump f (i+B) := by
  induction N with
  | zero =>
    have eq := run (h := h) (n := B+1) (Nat.zero_le (f (B+1)-2)) (by
      intro i _ hi
      have lo := ((cut i (h i)).mp le_rfl).1
      have up := (cut i (B+1)).mpr ⟨le_rfl, by omega⟩
      omega)
    simpa using eq
  | succ N ih =>
    have hle := Nat.sub_le_sub_right (hf (by omega : N+B+1 ≤ N+B+2)) 2
    have eq := run (h := h) (n := N+B+2) hle (by
      intro i hk hl
      have lo : ¬ h i ≤ N+B+1 := by
        intro he
        have := ((cut i _).mp he).2
        omega
      have up := (cut i (N+B+2)).mpr ⟨by omega, by omega⟩
      omega)
    rw [show N+1+B+1 = N+B+2 by omega, eq, ih, sum_range_succ, jump]
    ring

lemma identity {f h : ℕ → ℕ} {B : ℕ}
    (hf : Monotone f) (ht : Tendsto f atTop atTop) (hb : 2 ≤ f (B+1))
    (cut : ∀ k n, h k ≤ n ↔ B+1 ≤ n ∧ k+2 < f n) :
    Erdos270.series f + (∑' k, dropAt h k) =
      (∑ i ∈ range B, term f i) + (((B+1 : ℕ) : ℝ)+1)⁻¹ := by
  have hh : Monotone h := by
    intro i j hij
    obtain ⟨lo, hi⟩ := (cut j (h j)).mp le_rfl
    exact (cut i (h j)).mpr ⟨lo, by omega⟩
  obtain ⟨_, sj, orig⟩ := tails hf hb
  have top : Tendsto (fun N : ℕ => f (N+B+1)-2) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    obtain ⟨M, hm⟩ := eventually_atTop.1 (ht.eventually_ge_atTop (k+2))
    filter_upwards [eventually_ge_atTop M] with N hN
    have := hm (N+B+1) (by omega)
    omega
  have lim := (levels_summable hh).hasSum.tendsto_sum_nat.comp top
  have lim' := ((summable_nat_add_iff B).mpr sj).hasSum.tendsto_sum_nat
  have eq : (∑' k, dropAt h k) =
      A (B+1) 0 - A (B+1) (f (B+1)-2) + ∑' i, jump f (i+B) := by
    apply tendsto_nhds_unique lim
    simp only [Function.comp_def, finite_levels hf cut]
    exact tendsto_const_nhds.add lim'
  rw [eq, start]
  linarith

end OMA.InverseLevels

open OMA.InverseLevels

theorem OMA.solution : OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R2.H1 := by
  intro f h B hf ht hb cut
  refine ⟨(∑ i ∈ Finset.range B, (∏ j ∈ Finset.Icc (i+2) (i+1+f (i+1)), (j : ℚ))⁻¹) +
    (((B+1 : ℕ) : ℚ)+1)⁻¹, ?_⟩
  change Erdos270.series f + (∑' k, dropAt h k) = _
  rw [OMA.InverseLevels.identity hf ht hb cut]
  simp [term]
