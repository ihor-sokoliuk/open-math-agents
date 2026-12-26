import OMAReductions.R_oeis_a331544_R1

-- Reduction oeis-a331544.R1.H1.R2 of step oeis-a331544.R1.H1
-- Credit: @ihor-sokoliuk

/-!
# Comparing prime gaps by binomial moments of a void

We treat the single comparison in @vick33's reduction of @max-otc's statement.
Every earlier prime within radius R is a candidate. Its blockers consist of
the intervening primes and all later primes at most as far from the center.
A right-hand tie counts as a blocker. Thus a candidate with no blockers
is exactly a strict left win within the radius.
-/

namespace OMA.R_oeis_a331544_R1_H1_R2

open Filter Finset OMA.S_oeis_a331544
open scoped Topology

/-- Bonferroni for an arbitrary collection of candidate sets and blocker counts.
Each moment counts choices of a candidate and r distinct blockers. -/
def H1 : Prop :=
  ∀ (S : ℕ → Finset ℕ) (m : ℕ → ℕ → ℕ) (N k : ℕ),
    let M := fun r : ℕ => (∑ i ∈ range N, ∑ j ∈ S i, ((m i j).choose r : ℝ)) / N
    let F := fun t : ℕ => ∑ r ∈ range (t+1), (-1 : ℝ) ^ r * M r
    let V := (∑ i ∈ range N, ∑ j ∈ S i, if m i j = 0 then (1:ℝ) else 0) / N
    F (2*k+1) ≤ V ∧ V ≤ F (2*k)

/-- Fixed-order tests on prime patterns. The order k and scale B are
chosen before N, with no requirement of independence or a specified law. -/
def H2 : Prop :=
  let P := Nat.nth Nat.Prime
  let S := fun (B N i : ℕ) =>
    (range i).filter fun j => P i - P j ≤ B * (P N / N + 1)
  let m := fun i j : ℕ =>
    i - (j+1) + #((range (P i - P j)).filter fun a =>
      P (i+a+1) - P i ≤ P i - P j)
  let M := fun B N r : ℕ =>
    (∑ i ∈ range N, ∑ j ∈ S B N i, ((m i j).choose r : ℝ)) / N
  ∀ ε : ℝ, 0 < ε → ∃ B k : ℕ, 0 < B ∧ 1 / (B : ℝ) < ε ∧
    ∀ᶠ N : ℕ in atTop,
      let F := fun t : ℕ => ∑ r ∈ range (t+1), (-1 : ℝ) ^ r * M B N r
      1/2 - ε < F (2*k+1) ∧ F (2*k) < 1/2 + ε

theorem prime_mono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- The i-th prime's predecessor is unblocked exactly when the following
gap is strictly larger. The right search needs only h indices for radius h. -/
theorem clear_iff (i : ℕ) :
    let P := Nat.nth Nat.Prime
    Finset.card ((range (d i)).filter fun a => P (i+1+a+1) - P (i+1) ≤ d i) = 0 ↔
      d i < d (i+1) := by
  intro P
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  have pos : 0 < d i := Nat.sub_pos_of_lt (prime_mono (Nat.lt_succ_self i))
  constructor
  · intro empty
    by_contra! h
    exact empty 0 (mem_filter.mpr ⟨mem_range.mpr pos, h⟩)
  · intro lt a ha
    have le : P (i+1+1) ≤ P (i+1+a+1) := prime_mono.monotone (by omega)
    exact lt.not_ge ((Nat.sub_le_sub_right le _).trans (mem_filter.mp ha).2)

/-- For each center, the only possible unblocked left candidate is the
immediate predecessor. This also handles the empty sum at zero. -/
theorem local_void (R i : ℕ) :
    let P := Nat.nth Nat.Prime
    let m := fun j : ℕ => i - (j+1) + #((range (P i - P j)).filter fun a =>
      P (i+a+1) - P i ≤ P i - P j)
    (∑ j ∈ (range i).filter (fun j => P i - P j ≤ R),
      if m j = 0 then (1:ℝ) else 0) =
      if 1 ≤ i ∧ d (i-1) ≤ R ∧ d (i-1) < d i then 1 else 0 := by
  intro P m
  cases i with
  | zero => simp
  | succ i =>
    rw [sum_filter, sum_range_succ]
    have empty : (∑ j ∈ range i, if P (i+1) - P j ≤ R then
        (if m j = 0 then (1:ℝ) else 0) else 0) = 0 := by
      apply sum_eq_zero
      intro j hj
      have lt := mem_range.mp hj
      have ne : m j ≠ 0 := by unfold m; omega
      simp [ne]
    have crit : m i = 0 ↔ d i < d (i+1) := by
      simp only [m, Nat.sub_self, zero_add]
      exact clear_iff i
    simp only [empty, zero_add, crit]
    change (if d i ≤ R then _ else _) = _
    simp [ite_and]

/-- Summed loss from cutting off long gaps. -/
theorem tail (B N : ℕ) (hB : 0 < B) (hN : 0 < N) :
    let P := Nat.nth Nat.Prime
    let R := B * (P N / N + 1)
    (∑ i ∈ range N, if R < P i - P (i-1) then (1:ℝ) else 0) / N ≤ 1 / (B:ℝ) := by
  intro P R
  have telescope (n : ℕ) : (∑ i ∈ range n, (P i - P (i-1))) ≤ P (n-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Nat.add_sub_cancel]
      have h : P (n-1) ≤ P n := prime_mono.monotone (by omega)
      omega
  let t : ℕ := ∑ i ∈ range N, if R < P i - P (i-1) then 1 else 0
  have charge : t * R ≤ P N := by
    unfold t
    rw [sum_mul]
    refine le_trans (sum_le_sum ?_) ((telescope N).trans (prime_mono.monotone (by omega)))
    intro i _
    split <;> simp_all only [one_mul, zero_mul] <;> omega
  have scale : P N ≤ N * (P N / N + 1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_lt (P N) hN
    have := Nat.mod_add_div (P N) N
    omega
  have bound : t * B ≤ N := by
    apply le_of_mul_le_mul_right _ (Nat.succ_pos (P N / N))
    rw [mul_assoc]
    exact charge.trans scale
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  simpa only [t, Nat.cast_mul, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    using (Nat.cast_le (α := ℝ)).mpr bound

/-- The normalized weak count and the normalized truncated void count
sum to one up to the initial index and the long-gap tail. -/
theorem sandwich (B N : ℕ) (hB : 0 < B) (hN : 0 < N) :
    let P := Nat.nth Nat.Prime
    let S := fun (B N i : ℕ) =>
      (range i).filter fun j => P i - P j ≤ B * (P N / N + 1)
    let m := fun i j : ℕ =>
      i - (j+1) + #((range (P i - P j)).filter fun a =>
        P (i+a+1) - P i ≤ P i - P j)
    let V := (∑ i ∈ range N, ∑ j ∈ S B N i, if m i j = 0 then (1:ℝ) else 0) / N
    let D := (∑ i ∈ range N, if 1 ≤ i ∧ d i ≤ d (i-1) then (1:ℝ) else 0) / N
    V + D ≤ 1 ∧ 1 ≤ V + D + 1 / (N:ℝ) + 1 / (B:ℝ) := by
  intro P S m V D
  let R := B * (P N / N + 1)
  let v := fun i => ∑ j ∈ S B N i, if m i j = 0 then (1:ℝ) else 0
  let a := fun i => if 1 ≤ i ∧ d i ≤ d (i-1) then (1:ℝ) else 0
  let e := fun i : ℕ => if i = 0 then (1:ℝ) else 0
  let t := fun i => if R < P i - P (i-1) then (1:ℝ) else 0
  have row (i : ℕ) : v i + a i ≤ 1 ∧ 1 ≤ v i + a i + e i + t i := by
    have hv : v i = if 1 ≤ i ∧ d (i-1) ≤ R ∧ d (i-1) < d i then 1 else 0 :=
      local_void R i
    rw [hv]
    cases i with
    | zero => simp [a, e, t]
    | succ i =>
      change _ ∧ 1 ≤ _ + (if R < d i then (1:ℝ) else 0)
      simp only [a, e, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, add_zero,
        Nat.succ_le_succ_iff, Nat.zero_le, true_and]
      split_ifs <;> norm_num <;> omega
  have unit : (∑ _ ∈ range N, (1:ℝ)) / N = 1 := by simp [hN.ne']
  have initial : (∑ i ∈ range N, e i) = 1 := by simp [e, hN]
  constructor
  · have le := div_le_div_of_nonneg_right
      (sum_le_sum (s := range N) (fun i _ => (row i).1)) (Nat.cast_nonneg (α := ℝ) N)
    rw [sum_add_distrib, add_div, unit] at le
    exact le
  · have le := div_le_div_of_nonneg_right
      (sum_le_sum (s := range N) (fun i _ => (row i).2)) (Nat.cast_nonneg (α := ℝ) N)
    rw [unit, sum_add_distrib, sum_add_distrib, sum_add_distrib, initial,
      add_div, add_div, add_div] at le
    exact le.trans (add_le_add le_rfl (tail B N hB hN))


/-- The predicted binomial moments integrate (2t)^r / r! from 0 to B.
Their alternating series is the truncated left-win probability. -/
theorem poisson_series (B : ℕ) :
    Tendsto (fun t : ℕ => ∑ r ∈ range (t+1),
      (-1 : ℝ) ^ r * ((2*(B:ℝ))^(r+1) / (2 * ((r+1).factorial : ℝ))))
      atTop (𝓝 ((1 - Real.exp (-(2*(B:ℝ)))) / 2)) := by
  let x := (2:ℝ)*B
  have series : HasSum (fun r : ℕ => (-x)^r / (r.factorial : ℝ)) (Real.exp (-x)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-x)
  have rest : HasSum (fun r : ℕ => (-x)^(r+1) / ((r+1).factorial : ℝ))
      (Real.exp (-x) - 1) := by
    apply (hasSum_nat_add_iff (f := fun r : ℕ => (-x)^r / (r.factorial : ℝ))
      (g := Real.exp (-x) - 1) 1).mpr
    simpa using series
  have ht := (rest.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (-1 / 2 : ℝ)
  rw [show (-1/2 : ℝ) * (Real.exp (-x) - 1) = (1 - Real.exp (-x)) / 2 by ring] at ht
  apply ht.congr'
  filter_upwards with t
  simp only [Function.comp_apply, mul_sum]
  apply sum_congr rfl
  intro r _
  rw [neg_pow, pow_succ (-1 : ℝ)]
  unfold x
  ring

/-- A sufficient concrete moment law. This lemma involves no uniformity
in r or B. The law itself is a further hypothesis about primes. -/
theorem of_poisson (moments :
    let P := Nat.nth Nat.Prime
    let S := fun (B N i : ℕ) =>
      (range i).filter fun j => P i - P j ≤ B * (P N / N + 1)
    let m := fun i j : ℕ =>
      i - (j+1) + #((range (P i - P j)).filter fun a =>
        P (i+a+1) - P i ≤ P i - P j)
    let M := fun B N r : ℕ =>
      (∑ i ∈ range N, ∑ j ∈ S B N i, ((m i j).choose r : ℝ)) / N
    ∀ B : ℕ, 0 < B → ∀ r : ℕ, Tendsto (fun N => M B N r)
      atTop (𝓝 ((2*(B:ℝ))^(r+1) / (2 * ((r+1).factorial : ℝ))))) : H2 := by
  unfold H2
  intro P S m M ε hε
  obtain ⟨b, hb⟩ := exists_nat_one_div_lt hε
  let B := b + 1
  have pos : 0 < B := Nat.succ_pos _
  have bp : 0 < (B:ℝ) := by positivity
  have inv : 1 / (B:ℝ) < ε := by simpa [B] using hb
  have small : Real.exp (-(2*(B:ℝ))) < ε := by
    rw [Real.exp_neg, ← one_div]
    apply lt_trans _ inv
    exact one_div_lt_one_div_of_lt bp (by linarith [Real.add_one_le_exp (2*(B:ℝ))])
  let F := fun t : ℕ => ∑ r ∈ range (t+1),
    (-1 : ℝ)^r * ((2*(B:ℝ))^(r+1) / (2 * ((r+1).factorial : ℝ)))
  have ok : ∀ᶠ t : ℕ in atTop, 1/2 - ε < F t ∧ F t < 1/2 + ε :=
    ((poisson_series B).eventually_const_lt (by linarith)).and
      ((poisson_series B).eventually_lt_const (by linarith [Real.exp_pos (-(2*(B:ℝ))) ]))
  obtain ⟨k, hk⟩ := eventually_atTop.1 ok
  refine ⟨B, k, pos, inv, ?_⟩
  have limits (t : ℕ) : Tendsto (fun N => ∑ r ∈ range (t+1), (-1 : ℝ)^r * M B N r)
      atTop (𝓝 (F t)) :=
    tendsto_finsetSum _ (fun r _ => (moments B pos r).const_mul ((-1 : ℝ)^r))
  exact ((limits (2*k+1)).eventually_const_lt (hk _ (by omega)).1).and
    ((limits (2*k)).eventually_lt_const (hk _ (by omega)).2)

theorem main : H1 → H2 → OMA.R_oeis_a331544_R1.H1 := by
  intro bon moments
  let P := Nat.nth Nat.Prime
  let S := fun (B N i : ℕ) =>
    (range i).filter fun j => P i - P j ≤ B * (P N / N + 1)
  let m := fun i j : ℕ =>
    i - (j+1) + #((range (P i - P j)).filter fun a =>
      P (i+a+1) - P i ≤ P i - P j)
  unfold OMA.R_oeis_a331544_R1.H1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have pos : 0 < ε/3 := by positivity
  obtain ⟨B, k, hB, hscale, test⟩ := moments _ pos
  filter_upwards [test, eventually_gt_atTop (0 : ℕ),
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const pos]
    with N bounds hN hinv
  obtain ⟨lo, hi⟩ := bon (S B N) m N k
  obtain ⟨lower, upper⟩ := bounds
  obtain ⟨le, ge⟩ := sandwich B N hB hN
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith only [hi.trans_lt upper, ge, hinv, hscale]
  · linarith only [lower.trans_le lo, le, hε]

end OMA.R_oeis_a331544_R1_H1_R2
