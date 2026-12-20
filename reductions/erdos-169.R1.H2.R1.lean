import OMAReductions.R_erdos_169_R1

/-! A variance increment criterion for two-color van der Waerden numbers.
Internally intervals start at zero. We shift by one before bounding W. -/

namespace OMA.R_erdos_169_R1_H2_R1

open Filter Finset OMA.S_erdos_169

/-- Dispersion on a partition into long arithmetic progressions.
The variance is weighted by the lengths of the parts. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop,
    ∀ (N : ℕ) (c : ℕ → Bool), k ≤ N →
    k * (Real.log k)^2 ≤ Real.log N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d < N ∧ c (a+i*d) = c a) →
    (∀ b : Bool, (N : ℝ) ≤ 2*k * (∑ i ∈ range N, if c i = b then (1 : ℝ) else 0)) →
    let w : ℕ → ℝ := fun i => if c i = true then 1 else 0
    let ρ := (∑ i ∈ range N, w i) / (N : ℝ)
    let block : ℕ × ℕ × ℕ → Finset ℕ :=
      fun p => (range p.2.2).image fun j => p.1 + j*p.2.1
    ∃ S : Finset (ℕ × ℕ × ℕ),
      (S : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint block ∧ S.biUnion block = range N ∧
      (∀ p ∈ S, 0 < p.2.1 ∧ 0 < p.2.2 ∧
        Real.log N ≤ Real.log p.2.2 + δ * Real.sqrt k) ∧
      (N : ℝ) ≤ (4 : ℝ) * k * ∑ p ∈ S, (p.2.2 : ℝ) *
        (((∑ j ∈ range p.2.2, w (p.1 + j*p.2.1)) / (p.2.2 : ℝ)) - ρ)^2

/-- A coloring avoiding monochromatic progressions has a minimum mass
of both colors already from consecutive disjoint blocks. -/
def H2 : Prop :=
  ∀ (k N : ℕ) (c : ℕ → Bool), 0 < k → k ≤ N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d < N ∧ c (a+i*d) = c a) →
    ∀ b : Bool, (N : ℝ) ≤ 2*k * (∑ i ∈ range N, if c i = b then (1 : ℝ) else 0)

/-- Restricting a progression-free coloring along any increasing affine
map into its interval preserves the avoidance condition. -/
theorem pullback {k M N a d : ℕ} {c : ℕ → Bool}
    (h : ¬ ∃ x q : ℕ, 0 < q ∧ ∀ i < k, x+i*q < N ∧ c (x+i*q) = c x)
    (hd : 0 < d) (hmap : ∀ j < M, a+j*d < N) :
    ¬ ∃ x q : ℕ, 0 < q ∧ ∀ i < k, x+i*q < M ∧ c (a+(x+i*q)*d) = c (a+x*d) := by
  rintro ⟨x,q,hq,hp⟩
  apply h
  refine ⟨a+x*d,q*d,by positivity,?_⟩
  intro i hi
  rw [show a+x*d+i*(q*d) = a+(x+i*q)*d by ring]
  exact ⟨hmap _ (hp i hi).1, (hp i hi).2⟩

theorem block_sum (N : ℕ) (S : Finset (ℕ × ℕ × ℕ)) (f : ℕ → ℝ) :
    let block : ℕ × ℕ × ℕ → Finset ℕ :=
      fun p => (range p.2.2).image fun j => p.1 + j*p.2.1
    (S : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint block → S.biUnion block = range N →
    (∀ p ∈ S, 0 < p.2.1) →
    (∑ p ∈ S, ∑ j ∈ range p.2.2, f (p.1 + j*p.2.1)) = ∑ i ∈ range N, f i := by
  intro block hd hu hp
  rw [← hu, sum_biUnion hd]
  refine sum_congr rfl fun p h => ?_
  symm
  apply sum_image
  intro i _ j _ he
  exact Nat.eq_of_mul_eq_mul_right (hp p h) (Nat.add_left_cancel he)

theorem variance_gain {α : Type} (s : Finset α) (m x : α → ℝ) (N ρ K : ℝ)
    (hm : ∀ i ∈ s, 0 < m i) (hn : 0 < N)
    (h0 : ∑ i ∈ s, m i = N) (h1 : ∑ i ∈ s, m i * x i = N * ρ)
    (hv : N ≤ K * ∑ i ∈ s, m i * (x i - ρ)^2) :
    ∃ i ∈ s, K * ρ^2 + 1 ≤ K * (x i)^2 := by
  have hs : s.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at h0
    linarith
  have hvar : (∑ i ∈ s, m i * (x i - ρ)^2) =
      (∑ i ∈ s, m i * x i ^ 2) - 2*ρ*(∑ i ∈ s, m i*x i) + ρ^2*(∑ i ∈ s, m i) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hvar, h1, h0] at hv
  by_contra! h
  have hlt : K * (∑ i ∈ s, m i * x i ^ 2) < (K * ρ^2 + 1)*N := by
    rw [← h0, mul_sum, mul_sum]
    apply sum_lt_sum_of_nonempty hs
    intro i hi
    have := mul_lt_mul_of_pos_right (h i hi) (hm i hi)
    linarith
  linarith

/-- Bounded energy on a chain of affine restrictions. The score is 4k
times the squared density of true, so every step spends at least one
unit and at most 4k steps are possible. -/
theorem energy_bound (h₁ : H1) (h₂ : H2) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ (t N : ℕ) (c : ℕ → Bool), 0 < N →
      k * (Real.log k)^2 + t * (δ * Real.sqrt k) ≤ Real.log N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d < N ∧ c (a+i*d) = c a) →
      (4 : ℝ) * k * (((∑ i ∈ range N, if c i = true then (1 : ℝ) else 0) / (N : ℝ))^2) + t ≤
        4 * (k : ℝ) := by
  have ht : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h₁ δ hδ, eventually_ge_atTop 1, ht.eventually_ge_atTop 1] with k step hk hl
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  intro t
  induction t with
  | zero =>
    intro N c hN _ _
    have hpos : (0 : ℝ) < N := by positivity
    let x := (∑ i ∈ range N, if c i = true then (1 : ℝ) else 0) / (N : ℝ)
    have h0 : 0 ≤ x := div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) hpos.le
    have hx : x ≤ 1 := by
      apply (div_le_iff₀ hpos).mpr
      calc
        _ ≤ ∑ _i ∈ range N, (1 : ℝ) := sum_le_sum fun _ _ => by split <;> norm_num
        _ = _ := by simp
    change 4 * (k : ℝ) * x^2 + (↑(0 : ℕ) : ℝ) ≤ 4*k
    rw [Nat.cast_zero, add_zero]
    exact mul_le_of_le_one_right (by positivity) (by nlinarith)
  | succ t ih =>
    intro N c hN hlen havoid
    have hpos : (0 : ℝ) < N := by positivity
    have hbase : (k : ℝ) * (Real.log k)^2 ≤ Real.log N :=
      le_trans (le_add_of_nonneg_right (by positivity)) hlen
    have hkn : k ≤ N := by
      have hlog : Real.log k ≤ Real.log N := calc
        _ ≤ (Real.log k)^2 := by nlinarith
        _ ≤ (k : ℝ) * (Real.log k)^2 := le_mul_of_one_le_left (sq_nonneg _) hk'
        _ ≤ _ := hbase
      exact_mod_cast (Real.log_le_log_iff (by positivity) hpos).mp hlog
    obtain ⟨S, hd, hu, hp, hv⟩ := step N c hkn hbase havoid (h₂ k N c hk hkn havoid)
    let w : ℕ → ℝ := fun i => if c i = true then 1 else 0
    let ρ := (∑ i ∈ range N, w i) / (N : ℝ)
    let m : ℕ × ℕ × ℕ → ℝ := fun p => p.2.2
    let x : ℕ × ℕ × ℕ → ℝ := fun p =>
      (∑ j ∈ range p.2.2, w (p.1 + j*p.2.1)) / m p
    have hm (p) (ha : p ∈ S) : 0 < m p := by dsimp [m]; exact_mod_cast (hp p ha).2.1
    have hstep : ∀ p ∈ S, 0 < p.2.1 := fun p ha => (hp p ha).1
    have h0 : ∑ p ∈ S, m p = N := by
      simpa [m] using block_sum N S (fun _ => 1) hd hu hstep
    have h1 : ∑ p ∈ S, m p * x p = (N : ℝ) * ρ := by
      dsimp only [ρ]
      rw [mul_div_cancel₀ _ hpos.ne', ← block_sum N S w hd hu hstep]
      refine sum_congr rfl fun p ha => ?_
      exact mul_div_cancel₀ _ (hm p ha).ne'
    obtain ⟨p, ha, hg⟩ := variance_gain S m x N ρ (4*k) hm hpos h0 h1 hv
    obtain ⟨hstep', hsize, hcost⟩ := hp p ha
    have hmap : ∀ j < p.2.2, p.1+j*p.2.1 < N := by
      intro j hj
      apply mem_range.mp
      rw [← hu]
      exact mem_biUnion.mpr ⟨p, ha, mem_image_of_mem _ (mem_range.mpr hj)⟩
    have hlen' : (k : ℝ) * (Real.log k)^2 + t * (δ * Real.sqrt k) ≤ Real.log p.2.2 := by
      rw [Nat.cast_succ] at hlen
      linarith only [hlen, hcost]
    have hnext := ih p.2.2 (fun j => c (p.1+j*p.2.1)) hsize hlen'
      (pullback havoid hstep' hmap)
    change 4 * (k : ℝ) * (x p)^2 + t ≤ 4*k at hnext
    change 4 * (k : ℝ) * ρ^2 + ((t+1 : ℕ) : ℝ) ≤ 4*k
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hg, hnext]

theorem log_square_small {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, (Real.log k)^2 ≤ η * Real.sqrt k := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1/2)).def hη
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with k hk
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (Real.log (k : ℝ))), abs_of_nonneg (Real.sqrt_nonneg _)] at hk
  exact hk

theorem log_ceiling_exp {x : ℝ} (hx : 0 ≤ x) :
    let N := ⌈Real.exp x⌉₊
    0 < N ∧ x ≤ Real.log N ∧ Real.log N ≤ x + 1 := by
  intro N
  have he : Real.exp x ≤ N := Nat.le_ceil _
  have hp : (0 : ℝ) < N := (Real.exp_pos x).trans_le he
  refine ⟨by exact_mod_cast hp, ?_, ?_⟩
  · exact (Real.log_exp x).symm.trans_le (Real.log_le_log (Real.exp_pos _) he)
  · have hu : (N : ℝ) ≤ 2 * Real.exp x := by
      have h1 : 1 ≤ Real.exp x := Real.one_le_exp_iff.mpr hx
      have h2 : (N : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
      linarith
    have h := Real.log_le_log hp hu
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The explicit threshold follows from the energy budget before
taking the small-o limit. -/
theorem finite_threshold (h₁ : H1) (h₂ : H2) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      Real.log (W k) ≤ k * (Real.log k)^2 + (4*k+1) * (δ * Real.sqrt k) + 1 := by
  filter_upwards [energy_bound h₁ h₂ hδ] with k h
  let x := (k : ℝ) * (Real.log k)^2 + (4*k+1) * (δ * Real.sqrt k)
  let N := ⌈Real.exp x⌉₊
  have hx : 0 ≤ x := by dsimp [x]; positivity
  obtain ⟨hN, hlo, hhi⟩ := log_ceiling_exp hx
  have hsize : (k : ℝ) * (Real.log k)^2 +
      ((4*k+1 : ℕ) : ℝ) * (δ * Real.sqrt k) ≤ Real.log N := by
    push_cast
    exact hlo
  have hw : W k ≤ N := by
    apply Nat.sInf_le
    intro c
    let c' : ℕ → Bool := fun i => c (i+1)
    have hp : ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d < N ∧ c' (a+i*d) = c' a := by
      by_contra ha
      have H := h (4*k+1) N c' hN hsize ha
      push_cast at H
      have hp' : 0 ≤ 4 * (k : ℝ) *
          (((∑ i ∈ range N, if c' i = true then (1 : ℝ) else 0) / (N : ℝ))^2) := by positivity
      linarith only [H, hp']
    obtain ⟨a,d,hd,hs⟩ := hp
    refine ⟨a+1,d,hd,?_,?_⟩
    · intro i hi
      have := (hs i hi).1
      omega
    · intro i hi
      rw [show a+1+i*d = a+i*d+1 by omega]
      exact (hs i hi).2
  by_cases hw0 : W k = 0
  · rw [hw0, Nat.cast_zero, Real.log_zero]
    exact add_nonneg hx zero_le_one
  · have hwpos : (0 : ℝ) < W k := by positivity
    exact (Real.log_le_log hwpos (by exact_mod_cast hw : (W k : ℝ) ≤ N)).trans hhi

theorem main : H1 → H2 → OMA.R_erdos_169_R1.H2 := by
  intro h₁ h₂ ε hε
  let δ := ε/7
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ht : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [finite_threshold h₁ h₂ hδ, log_square_small hδ, eventually_ge_atTop 1,
    ht.eventually_ge_atTop 1] with k h hs hk hl
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hb : 1 ≤ (k : ℝ) * (Real.log k)^2 := one_le_mul_of_one_le_of_one_le hk' (by nlinarith)
  have hsmall := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ k)
  have hcost := mul_le_mul_of_nonneg_right hk' (show 0 ≤ δ * Real.sqrt k by positivity)
  dsimp [δ] at h hsmall hcost
  linarith only [h, hb, hsmall, hcost]

end OMA.R_erdos_169_R1_H2_R1
