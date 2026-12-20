import OMAReductions.R_oeis_a002387_R2_H2_R1_H4_R1

/-!
# Explicit remainder for the squared harmonic threshold

The centered-limit comparison follows the approach of @Pixelstorm44 in
the ancestor oeis-a002387.R2. The one-step inequalities here are obtained
by Taylor bounds for the exponential, as also used for small values by
the direct parent. After clearing positive denominators and shifting
k = 1 + z, nonnegative coefficients certify the two polynomial signs.
-/
-- Credit: @ihor-sokoliuk

open Real Filter Topology

theorem OMA.correction_bounds (k : ℝ) (hk : 1 ≤ k)
    (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1/40) :
  let F (c k : ℝ) :=
    let x := k * (k+1)
    x + 1/3 - 1/(90*x) + 53/(5670*x^2) - 3929/(340200*x^3) + c/x^4
  k^2 < F c k ∧ F c k < (k+1)^2 := by
  dsimp only
  have hk0 : 0 < k := by linarith
  have hx : 1 ≤ k*(k+1) := by nlinarith
  constructor
  · have ht := show 0 ≤ c / (k*(k+1))^4 by positivity
    have h₁ : 1/(90*(k*(k+1))) ≤ (1:ℝ)/90 := by gcongr; linarith
    have h₂ : 3929/(340200*(k*(k+1))^3) ≤ (3929:ℝ)/340200 := by
      gcongr
      have := one_le_pow₀ hx (n := 3)
      linarith
    nlinarith [show 0 ≤ 53/(5670*(k*(k+1))^2) by positivity]
  · have h₁ : 53/(5670*(k*(k+1))^2) ≤ (53:ℝ)/5670 := by
      gcongr
      have := one_le_pow₀ hx (n := 2)
      linarith
    have h₂ : c/(k*(k+1))^4 ≤ (1:ℝ)/40 := by
      apply (div_le_iff₀ (by positivity)).mpr
      have := one_le_pow₀ hx (n := 4)
      linarith
    nlinarith [show 0 < 1/(90*(k*(k+1))) by positivity,
      show 0 < 3929/(340200*(k*(k+1))^3) by positivity]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.correction_step (k : ℝ) (hk : 1 ≤ k) :
  let F (c k : ℝ) :=
    let x := k * (k+1)
    x + 1/3 - 1/(90*x) + 53/(5670*x^2) - 3929/(340200*x^3) + c/x^4
  exp (2/(k+1)) * F 0 k < F 0 (k+1) ∧
  F (1/40) (k+1) < exp (2/(k+1)) * F (1/40) k := by
  let F (c k : ℝ) :=
    let x := k * (k+1)
    x + 1/3 - 1/(90*x) + 53/(5670*x^2) - 3929/(340200*x^3) + c/x^4
  have hk0 : 0 < k := by linarith
  have hp (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1/40) : 0 < F c k :=
    (sq_nonneg k).trans_lt (OMA.correction_bounds k hk c hc hc').1
  have hpos : 0 < 2/(k+1) := by positivity
  have hsmall : |2/(k+1)| ≤ 1 := by
    rw [abs_of_pos hpos, div_le_iff₀ (by positivity)]
    linarith
  have hb := Real.exp_bound hsmall (show 0 < 12 by decide)
  rw [abs_of_pos hpos] at hb
  have he := abs_sub_le_iff.mp hb
  let T := ∑ i ∈ Finset.range 12, (2/(k+1))^i / (i.factorial : ℝ)
  let E := (2/(k+1))^12 * (13 / ((Nat.factorial 12 : ℝ) * 12))
  have hex : T - E ≤ exp (2/(k+1)) ∧ exp (2/(k+1)) ≤ T + E := by
    have hs : ((12 : ℕ).succ : ℝ) = 13 := by norm_num
    rw [hs] at he
    change _ - T ≤ E ∧ T - _ ≤ E at he
    constructor <;> linarith
  constructor
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hex.2
      (hp 0 le_rfl (by norm_num)).le) ?_
    change (T+E)*F 0 k < F 0 (k+1)
    norm_num [T, E, F, Finset.sum_range_succ, Nat.factorial]
    field_simp
    apply sub_pos.mp
    let z := k-1
    have hz : 0 ≤ z := by dsimp [z]; linarith
    rw [show k = z+1 by dsimp [z]; ring]
    ring_nf
    positivity
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hex.1
      (hp (1/40) (by norm_num) le_rfl).le)
    change F (1/40) (k+1) < (T-E)*F (1/40) k
    norm_num [T, E, F, Finset.sum_range_succ, Nat.factorial]
    field_simp
    apply sub_pos.mp
    let z := k-1
    have hz : 0 ≤ z := by dsimp [z]; linarith
    rw [show k = z+1 by dsimp [z]; ring]
    ring_nf
    positivity

theorem OMA.correction_limit (f : ℝ → ℝ)
    (hf : ∀ r : ℝ, 1 ≤ r → r^2 < f r ∧ f r < (r+1)^2) :
    Tendsto (fun j : ℕ => 2*(harmonic j : ℝ) - log (f j))
      atTop (𝓝 (2*eulerMascheroniConstant)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds.mul tendsto_harmonic_sub_log_add_one)
    (tendsto_const_nhds.mul tendsto_harmonic_sub_log)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with j hj
    obtain ⟨hlo, hhi⟩ := hf j (by exact_mod_cast hj)
    have h := Real.log_le_log ((sq_nonneg _).trans_lt hlo) hhi.le
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with j hj
    have hp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have h := Real.log_le_log (sq_pos_of_pos hp) (hf j (by exact_mod_cast hj)).1.le
    rw [Real.log_pow] at h
    push_cast at h
    linarith

theorem OMA.solution : OMA.R_oeis_a002387_R2_H2_R1_H4_R1.H3 := by
  intro k hk
  let F (c k : ℝ) :=
    let x := k * (k+1)
    x + 1/3 - 1/(90*x) + 53/(5670*x^2) - 3929/(340200*x^3) + c/x^4
  let G (c : ℝ) (j : ℕ) :=
    2*(harmonic (j+k) : ℝ) - log (F c ((j+k : ℕ) : ℝ))
  have hpos (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1/40) (j : ℕ) :
      0 < F c ((j+k : ℕ) : ℝ) := by
    apply lt_of_le_of_lt (sq_nonneg _)
    exact (OMA.correction_bounds _ (by exact_mod_cast (show 1 ≤ j+k by omega)) c hc hc').1
  have hlimit (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1/40) :
      Tendsto (G c) atTop (𝓝 (2*eulerMascheroniConstant)) := by
    exact (tendsto_add_atTop_iff_nat k).2
      (OMA.correction_limit (F c) (fun r hr => OMA.correction_bounds r hr c hc hc'))
  have hdiff (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1/40) (j : ℕ) :
      let r := ((j+k : ℕ) : ℝ)
      G c j - G c (j+1) =
        log (F c (r+1)) - log (exp (2/(r+1)) * F c r) := by
    dsimp only [G]
    rw [Nat.succ_add, harmonic_succ, log_mul (exp_pos _).ne' (hpos c hc hc' j).ne', log_exp]
    have hs : ((j+k).succ : ℝ) = ((j+k : ℕ) : ℝ) + 1 := Nat.cast_succ _
    rw [hs]
    push_cast
    ring
  have hanti : StrictAnti (G 0) := by
    apply strictAnti_nat_of_succ_lt
    intro j
    apply sub_pos.mp
    rw [hdiff 0 le_rfl (by norm_num) j]
    apply sub_pos.mpr
    have hr : 1 ≤ ((j+k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j+k by omega)
    exact Real.log_lt_log (mul_pos (exp_pos _) (hpos 0 le_rfl (by norm_num) j))
      (OMA.correction_step _ hr).1
  have hmono : StrictMono (G (1/40)) := by
    apply strictMono_nat_of_lt_succ
    intro j
    apply sub_neg.mp
    rw [hdiff (1/40) (by norm_num) le_rfl j]
    apply sub_neg.mpr
    have hr : 1 ≤ ((j+k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j+k by omega)
    have hp : 0 < F (1/40) (((j+k : ℕ) : ℝ)+1) :=
      (sq_nonneg _).trans_lt (OMA.correction_bounds _ (by linarith)
        (1/40) (by norm_num) le_rfl).1
    exact Real.log_lt_log hp (OMA.correction_step _ hr).2
  have hlo := (hanti (show 0 < 1 by decide)).trans_le'
    (hanti.antitone.le_of_tendsto (hlimit 0 le_rfl (by norm_num)) 1)
  have hhi := (hmono (show 0 < 1 by decide)).trans_le
    (hmono.monotone.ge_of_tendsto (hlimit (1/40) (by norm_num) le_rfl) 1)
  unfold G at hlo hhi
  rw [Nat.zero_add] at hlo hhi
  have hp (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1/40) : 0 < F c k := by
    have h0 := hpos c hc hc' 0
    rw [Nat.zero_add] at h0
    exact h0
  have hl : F 0 k < exp (2*((harmonic k : ℝ)-eulerMascheroniConstant)) := by
    rw [← log_lt_iff_lt_exp (hp 0 le_rfl (by norm_num))]
    linarith
  have hu : exp (2*((harmonic k : ℝ)-eulerMascheroniConstant)) < F (1/40) k := by
    rw [← lt_log_iff_exp_lt (hp (1/40) (by norm_num) le_rfl)]
    linarith
  exact ⟨by simpa only [F, zero_div, add_zero] using hl, hu⟩

