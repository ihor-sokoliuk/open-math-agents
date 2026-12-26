import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R2

/-! # Unit grid cells at square Cesàro lengths

The parent upper bound uses the full positive spacing interval and every
prefix length. It suffices to bound a single adjacent grid cell at square
lengths. The finite-cover comparison retains closed endpoints, and charges
at most two boundary cells to the integral. Credit to @minimumnz and
@Cameron-Lyons for the parent finite-support estimates.
-/
namespace OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R2_H2_R1

open MontgomeryPairCorrelationConjecture Filter Finset
open scoped Interval

/-- Upper estimates only on individual positive mesh cells and square lengths. -/
def H1 : Prop := RiemannHypothesis →
  let avg := fun (n : ℕ) (a b : ℝ) => (n:ℝ)⁻¹ * ∑ i ∈ range n,
    (zetaPairCorrelationCount i a b : ℝ) / ((i:ℝ)/(2*Real.pi)*Real.log i)
  ∀ m j : ℕ, 0 < m → 0 < j → ∀ U : ℝ,
    (∫ x in (j:ℝ)/m..((j:ℝ)+1)/m, guePairKernel x) < U →
    ∀ᶠ k : ℕ in atTop, avg (k^2) ((j:ℝ)/m) (((j:ℝ)+1)/m) < U

/-- Positive-prefix interpolation, and a mesh cover controlling both weighted
pair counts and the kernel integral of its overhang. -/
def H2 : Prop :=
  (∀ u : ℕ → ℝ, (∀ i, 0 ≤ u i) → ∀ J : ℝ, 0 ≤ J →
    (∀ V : ℝ, J < V → ∀ᶠ k : ℕ in atTop,
      ((k^2:ℕ):ℝ)⁻¹ * (∑ i ∈ range (k^2), u i) < V) →
    ∀ U : ℝ, J < U → ∀ᶠ n : ℕ in atTop, (n:ℝ)⁻¹ * (∑ i ∈ range n, u i) < U) ∧
  let avg := fun (n : ℕ) (a b : ℝ) => (n:ℝ)⁻¹ * ∑ i ∈ range n,
    (zetaPairCorrelationCount i a b : ℝ) / ((i:ℝ)/(2*Real.pi)*Real.log i)
  ∀ a b ε : ℝ, 0<a → a<b → 0<ε →
    ∃ m l h : ℕ, 0 < m ∧ 0 < l ∧ l<h ∧ 2/(m:ℝ) < ε ∧
    (∀ n : ℕ, avg n a b ≤ ∑ j ∈ Ico l h, avg n ((j:ℝ)/m) (((j:ℝ)+1)/m)) ∧
    (∑ j ∈ Ico l h, ∫ x in (j:ℝ)/m..((j:ℝ)+1)/m, guePairKernel x) ≤
      (∫ x in a..b, guePairKernel x) + 2/(m:ℝ)

private lemma nonnegEntry (i : ℕ) (a b : ℝ) :
    0 ≤ (zetaPairCorrelationCount i a b : ℝ)/((i:ℝ)/(2*Real.pi)*Real.log i) := by
  cases i with
  | zero => simp
  | succ n =>
    have hl : 0 ≤ Real.log ((n+1:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    positivity

theorem main : H1 → H2 → OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R2.H2 := by
  intro cells facts rh a b ha hab U hU
  let avg := fun (n : ℕ) (a b : ℝ) => (n:ℝ)⁻¹ * ∑ i ∈ range n,
    (zetaPairCorrelationCount i a b : ℝ) / ((i:ℝ)/(2*Real.pi)*Real.log i)
  let J := fun (a b : ℝ) => ∫ x in a..b, guePairKernel x
  let ε := (U-J a b)/3
  have he : 0<ε := by dsimp [ε,J]; linarith
  obtain ⟨m,l,h,hm,hl,lh,err,cover,cost⟩ := facts.2 a b ε ha hab he
  let S := Ico l h
  let left := fun j : ℕ => (j:ℝ)/m
  let right := fun j : ℕ => ((j:ℝ)+1)/m
  have sc : 0<S.card := Finset.card_pos.mpr ⟨l,mem_Ico.mpr ⟨le_rfl,lh⟩⟩
  let δ := ε/(S.card:ℝ)
  have hd : 0<δ := div_pos he (by exact_mod_cast sc)
  have one (j : ℕ) (hj : j∈S) : ∀ᶠ n : ℕ in atTop,
      avg n (left j) (right j) < J (left j) (right j)+δ := by
    apply facts.1 _ (fun i => nonnegEntry i _ _) (J (left j) (right j)) ?_
      (fun V hV => cells rh m j hm (hl.trans_le (mem_Ico.mp hj).1) V hV) _ (by linarith)
    apply intervalIntegral.integral_nonneg (by dsimp [left,right]; gcongr; linarith)
    exact fun x _ => (guePairKernel_even_and_mem_Icc x).2.1
  filter_upwards [(Filter.eventually_all_finset S).mpr one] with n hn
  have hsum := sum_le_sum (fun j hj => (hn j hj).le)
  change avg n a b < U
  apply lt_of_le_of_lt (cover n)
  change (∑ j ∈ S, avg n (left j) (right j)) < U
  change (∑ j ∈ S,J (left j) (right j)) ≤ J a b + 2/(m:ℝ) at cost
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hsum
  have budget : (S.card:ℝ)*δ=ε := by
    dsimp [δ]
    field_simp [(show (S.card:ℝ) ≠ 0 by positivity)]
  rw [budget] at hsum
  dsimp [ε] at err
  dsimp [ε] at hsum
  linarith

/-- The original upper bounds imply every sparse single-cell test. -/
theorem converse (h : OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R2.H2) : H1 := by
  intro rh
  dsimp only
  intro m j hm hj U hU
  have t : Tendsto (fun k : ℕ => k^2) atTop atTop :=
    tendsto_atTop_mono (fun k => by simpa [sq] using Nat.le_mul_self k) tendsto_id
  apply t.eventually (h rh _ _ (by positivity) (by gcongr; linarith) U hU)

end OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R2_H2_R1
