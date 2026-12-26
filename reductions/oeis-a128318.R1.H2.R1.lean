import OMAReductions.R_oeis_a128318_R1

-- Credit: @ihor-sokoliuk
/-!
# Weighted plane binary trees and a one-sided Tauberian criterion

The two coefficient identities below adapt the parent reduction
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a128318.R1.lean
The weighted tree interpretation was suggested in the sibling reduction
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a128318.R2.lean
The disjoint union of ordered subtree pairs follows Mathlib's
Combinatorics/Enumerative/Catalan/Tree.lean.
-/

namespace OMA.R_oeis_a128318_R1_H2_R1

open BinaryTree Finset Filter
open Finset.HasAntidiagonal.antidiagonal (fst_le snd_le)

/-- Each internal node contributes k+1 plus its depth. The root has depth
zero. A tree with m internal nodes already fits any truncation of depth m. -/
def H1 : Prop :=
  let w : BinaryTree Unit → ℕ → ℕ :=
    BinaryTree.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ _ _ l r k => (k+1) * (l (k+1) * r (k+1)))
  ∀ m d k : ℕ, m ≤ d →
    PowerSeries.coeff m (OMA.S_oeis_a128318.trunc d k) =
      ∑ t ∈ treesOfNumNodesEq m, w t k

/-- A mean estimate for the normalized weights at level one. -/
def H2 : Prop :=
  let w : BinaryTree Unit → ℕ → ℕ :=
    BinaryTree.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ _ _ l r k => (k+1) * (l (k+1) * r (k+1)))
  let x := fun m : ℕ =>
    ((∑ t ∈ treesOfNumNodesEq m, w t 1 : ℕ) : ℝ) * Real.sqrt ((m : ℝ)+1) /
      (((m+1).factorial : ℝ) * (8/3 : ℝ)^m)
  Tendsto (fun n : ℕ => (n⁻¹ : ℝ) * ∑ i ∈ range n, x i) atTop (nhds (4/3))

/-- One-sided slow decrease on multiplicative intervals. The ratio of
their endpoints can be chosen as close to one as necessary. -/
def H3 : Prop :=
  let w : BinaryTree Unit → ℕ → ℕ :=
    BinaryTree.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ _ _ l r k => (k+1) * (l (k+1) * r (k+1)))
  let x := fun m : ℕ =>
    ((∑ t ∈ treesOfNumNodesEq m, w t 1 : ℕ) : ℝ) * Real.sqrt ((m : ℝ)+1) /
      (((m+1).factorial : ℝ) * (8/3 : ℝ)^m)
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    ∀ i j : ℕ, K*n ≤ i → i ≤ j → j ≤ (K+3)*n → x i ≤ x j + ε

open PowerSeries OMA.S_oeis_a128318 in
theorem root_step (d m k : ℕ) :
    coeff (m+1) (OMA.S_oeis_a128318.trunc (d+1) k) =
      (k+1) * ∑ j ∈ range (m+1), coeff j (OMA.S_oeis_a128318.trunc d (k+1)) *
        coeff (m-j) (OMA.S_oeis_a128318.trunc d (k+1)) := by
  rw [OMA.S_oeis_a128318.trunc, map_add, coeff_one, if_neg (by omega), zero_add]
  have eq : C (k+1) * X * (OMA.S_oeis_a128318.trunc d (k+1))^2 =
      X * (C (k+1) * (OMA.S_oeis_a128318.trunc d (k+1) * OMA.S_oeis_a128318.trunc d (k+1))) := by ring
  rw [eq, coeff_succ_X_mul, coeff_C_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => coeff a (OMA.S_oeis_a128318.trunc d (k+1)) * coeff b (OMA.S_oeis_a128318.trunc d (k+1))) m]

theorem tree_step (w : BinaryTree Unit → ℕ → ℕ)
    (node : ∀ a b k, w (BinaryTree.node () a b) k = (k+1)*(w a (k+1)*w b (k+1)))
    (m k : ℕ) :
    (∑ t ∈ treesOfNumNodesEq (m+1), w t k) =
      (k+1) * ∑ j ∈ range (m+1), (∑ t ∈ treesOfNumNodesEq j, w t (k+1)) *
        (∑ t ∈ treesOfNumNodesEq (m-j), w t (k+1)) := by
  rw [treesOfNumNodesEq_succ, sum_biUnion]
  · rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (∑ t ∈ treesOfNumNodesEq a, w t (k+1)) *
          (∑ t ∈ treesOfNumNodesEq b, w t (k+1))) m, mul_sum]
    apply sum_congr rfl
    rintro ⟨a,b⟩ _
    rw [pairwiseNode, sum_map, sum_product]
    rw [sum_mul, mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun y _ => node x y k
  · simp_rw [Set.PairwiseDisjoint, Set.Pairwise, disjoint_left]
    aesop

/-- A convergent Cesàro mean controls any block of n consecutive terms
beginning at Kn, for fixed positive K. -/
theorem block_mean (x : ℕ → ℝ) (L : ℝ)
    (mean : Tendsto (fun n : ℕ => (n⁻¹ : ℝ) * ∑ i ∈ range n, x i) atTop (nhds L))
    (K : ℕ) (hk : 0 < K) :
    Tendsto (fun n : ℕ => (n⁻¹ : ℝ) * ∑ i ∈ range n, x (K*n+i)) atTop (nhds L) := by
  let A := fun n : ℕ => (n⁻¹ : ℝ) * ∑ i ∈ range n, x i
  have sc (k : ℕ) (h : 0 < k) :
      Tendsto (fun n => (k:ℝ) * A (k*n)) atTop (nhds ((k:ℝ)*L)) := by
    have lim : Tendsto (fun n : ℕ => k*n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n h) tendsto_id
    exact (mean.comp lim).const_mul _
  have sub := (sc (K+1) (by omega)).sub (sc K hk)
  rw [show ((K+1:ℕ):ℝ)*L - (K:ℝ)*L = L by push_cast; ring] at sub
  refine sub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hk' : (0:ℝ) < K := by positivity
  simp only [A, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [Nat.succ_mul, sum_range_add]
  field_simp
  ring

/-- Tauberian transfer. Bracket m between (K+1)n and (K+2)n.
The preceding block bounds x(m) from below and the following block
bounds it from above. Only downward changes need control. -/
theorem mean_iff (x : ℕ → ℝ) (L : ℝ) :
    Tendsto x atTop (nhds L) ↔
    Tendsto (fun n : ℕ => (n⁻¹ : ℝ) * ∑ i ∈ range n, x i) atTop (nhds L) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ i j : ℕ, K*n ≤ i → i ≤ j → j ≤ (K+3)*n → x i ≤ x j + ε := by
  constructor
  · intro conv
    refine ⟨conv.cesaro, fun ε hε => ⟨1, by decide, ?_⟩⟩
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp conv (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn
    intro i j hi hij _
    have l := hN i (by omega)
    have r := hN j (by omega)
    rw [Real.dist_eq, abs_lt] at l r
    linarith
  rintro ⟨mean, slow⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K,hK,dec⟩ := slow (ε/3) (by positivity)
  have left := block_mean x L mean K hK
  have right := block_mean x L mean (K+2) (by omega)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (dec.and
    ((Metric.tendsto_nhds.1 left (ε/3) (by positivity)).and
      (Metric.tendsto_nhds.1 right (ε/3) (by positivity))))
  refine ⟨(N+K+1)*(K+1), ?_⟩
  intro m hm
  let n := m / (K+1)
  have hn : N+K+1 ≤ n := (Nat.le_div_iff_mul_le (by omega)).mpr hm
  have lo : (K+1)*n ≤ m := Nat.mul_div_le _ _
  have hi : m ≤ (K+2)*n := by
    have := Nat.mod_add_div m (K+1)
    change m % (K+1) + (K+1)*n = m at this
    have hmod := Nat.mod_lt m (show 0 < K+1 by omega)
    simp only [Nat.add_mul, one_mul] at this ⊢
    omega
  have npos : 0 < n := by omega
  obtain ⟨control, l, r⟩ := hN n (by omega)
  simp only [Real.dist_eq, abs_lt] at l r
  have lower : (n⁻¹:ℝ) * (∑ i ∈ range n, x (K*n+i)) ≤ x m + ε/3 := by
    apply (inv_mul_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
    calc
      _ ≤ ∑ _i ∈ range n, (x m + ε/3) := by
        apply sum_le_sum
        intro i hi'
        rw [mem_range] at hi'
        apply control
        all_goals
          simp only [Nat.add_mul, one_mul] at lo hi ⊢
          omega
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have upper : x m - ε/3 ≤ (n⁻¹:ℝ) * (∑ i ∈ range n, x ((K+2)*n+i)) := by
    apply (le_inv_mul_iff₀ (by positivity : (0:ℝ) < n)).mpr
    calc
      _ = ∑ _i ∈ range n, (x m - ε/3) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi'
        rw [mem_range] at hi'
        apply sub_le_iff_le_add.mpr
        apply control
        all_goals
          simp only [Nat.add_mul, one_mul] at lo hi ⊢
          omega
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Transfer a proposed positive leading constant at level one. No
particular value for the limit is needed for this identity. -/
theorem normalized_iff (trees : H1) (L : ℝ) (pos : 0 < L) :
    Asymptotics.IsEquivalent atTop
      (fun m : ℕ => ((PowerSeries.coeff m (OMA.S_oeis_a128318.trunc (m+1) 1) : ℕ) : ℝ))
      (fun m : ℕ => L * ((m+1).factorial : ℝ) * (8/3 : ℝ)^m / Real.sqrt ((m:ℝ)+1)) ↔
    let w : BinaryTree Unit → ℕ → ℕ :=
      BinaryTree.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
        (fun _ _ _ l r k => (k+1) * (l (k+1) * r (k+1)))
    let x := fun m : ℕ =>
      ((∑ t ∈ treesOfNumNodesEq m, w t 1 : ℕ) : ℝ) * Real.sqrt ((m : ℝ)+1) /
        (((m+1).factorial : ℝ) * (8/3 : ℝ)^m)
    Tendsto x atTop (nhds L) := by
  let b := fun m : ℕ =>
    ((PowerSeries.coeff m (OMA.S_oeis_a128318.trunc (m+1) 1) : ℕ) : ℝ)
  let g := fun m : ℕ =>
    L * ((m+1).factorial : ℝ) * (8/3 : ℝ)^m / Real.sqrt ((m:ℝ)+1)
  have nz : ∀ᶠ m in atTop, g m ≠ 0 := by
    filter_upwards with m
    unfold g
    positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one nz]
  let w : BinaryTree Unit → ℕ → ℕ :=
    BinaryTree.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ _ _ l r k => (k+1) * (l (k+1) * r (k+1)))
  let x := fun m : ℕ =>
    ((∑ t ∈ treesOfNumNodesEq m, w t 1 : ℕ) : ℝ) * Real.sqrt ((m : ℝ)+1) /
      (((m+1).factorial : ℝ) * (8/3 : ℝ)^m)
  have eq (m : ℕ) : (b / g) m * L = x m := by
    simp only [Pi.div_apply, b, g, x, trees m (m+1) 1 (by omega)]
    field_simp
    ring
  change Tendsto (b / g) atTop (nhds 1) ↔ Tendsto x atTop (nhds L)
  constructor
  · intro h
    have hL := h.mul_const L
    rw [one_mul] at hL
    exact hL.congr (fun m => eq m)
  · intro h
    have hL := h.div_const L
    rw [div_self pos.ne'] at hL
    exact hL.congr (fun m => (div_eq_iff pos.ne').mpr (eq m).symm)

theorem criterion (trees : H1) :
    OMA.R_oeis_a128318_R1.H2 ↔ H2 ∧ H3 := by
  unfold OMA.R_oeis_a128318_R1.H2
  rw [normalized_iff trees (4/3) (by norm_num)]
  exact mean_iff _ _

theorem main : H1 → H2 → H3 → OMA.R_oeis_a128318_R1.H2 := by
  intro trees mean slow
  exact (criterion trees).mpr ⟨mean, slow⟩

end OMA.R_oeis_a128318_R1_H2_R1
