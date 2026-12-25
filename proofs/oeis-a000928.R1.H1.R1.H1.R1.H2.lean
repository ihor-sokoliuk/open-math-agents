import OMAReductions.R_oeis_a000928_R1_H1_R1_H1_R1

/-!
# Stability of prime averages under relative errors

Credit: @ihor-sokoliuk

The nonnegative sequence A need not be bounded. The proof first shows that
the average difference is little-o of one plus the average of A.
-/

open Finset Filter
open scoped Topology

namespace IrregularBaseline

-- Credit: @i-qedaudit
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fb0f6d227202f1c09580199866a508570c2cd4b/reductions/oeis-a000928.R1.H1.R2.lean (via LTS Wiki)
lemma prime_sum (f : ℕ → ℝ) (x : ℕ) :
    (∑ p ∈ (range (x+1)).filter Nat.Prime, f p) =
      ∑ i ∈ range (Nat.primeCounting x), f (Nat.nth Nat.Prime i) := by
  have inf := Nat.infinite_setOfPred_prime
  have same : (range (x+1)).filter Nat.Prime =
      (range (Nat.primeCounting x)).image (Nat.nth Nat.Prime) := by
    ext p
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨lt,hp⟩
      refine ⟨Nat.count Nat.Prime p,?_,Nat.nth_count hp⟩
      change Nat.count Nat.Prime p < Nat.count Nat.Prime (x+1)
      apply (Nat.lt_nth_iff_count_lt inf).mpr
      simpa only [Nat.nth_count hp] using lt
    · rintro ⟨i,lt,rfl⟩
      exact ⟨(Nat.lt_nth_iff_count_lt inf).mp lt,Nat.prime_nth_prime _⟩
  rw [same,Finset.sum_image]
  exact fun i _ j _ hij => (Nat.nth_strictMono inf).injective hij

lemma prime_mean {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun x : ℕ => (∑ p ∈ (range (x+1)).filter Nat.Prime, f p) / (((range (x+1)).filter Nat.Prime).card:ℝ))
      atTop (𝓝 L) := by
  have hn : Tendsto (Nat.nth Nat.Prime) atTop atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have source := (hf.comp hn).cesaro.comp Nat.tendsto_primeCounting
  refine source.congr (fun x => ?_)
  change ((Nat.primeCounting x:ℝ)⁻¹ * ∑ i ∈ range (Nat.primeCounting x), f (Nat.nth Nat.Prime i)) = _
  rw [prime_sum,div_eq_inv_mul, OMA.R_oeis_a000928_R1.primeCounting_eq_card x]

lemma relative_mean (A B : ℕ → ℝ) (ha : ∀ p, 0 ≤ A p)
    (h : Tendsto (fun p => (A p - B p) / (1 + A p)) atTop (𝓝 0)) :
    let mean := fun (f : ℕ → ℝ) (x : ℕ) =>
      (∑ p ∈ (range (x+1)).filter Nat.Prime, f p) /
        (((range (x+1)).filter Nat.Prime).card : ℝ)
    Tendsto (fun x => (mean A x - mean B x) / (1 + mean A x)) atTop (𝓝 0) := by
  intro mean
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / 2
  have hη : 0 < η := half_pos hε
  let C := fun p => max 0 (|A p - B p| - η * (1 + A p))
  have hc : Tendsto C atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.tendsto_nhds.mp h η hη] with p hp
    have hpos : 0 < 1 + A p := by linarith [ha p]
    rw [Real.dist_eq, sub_zero,abs_div,abs_of_pos hpos,div_lt_iff₀ hpos] at hp
    exact (max_eq_left (sub_nonpos.mpr hp.le)).symm
  filter_upwards [Metric.tendsto_nhds.mp (prime_mean hc) η hη,
    eventually_ge_atTop 2] with x hx h2
  let S := (range (x+1)).filter Nat.Prime
  have hs : 0 < S.card := card_pos.mpr ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩
  have hs' : (0:ℝ) < S.card := by exact_mod_cast hs
  have hma : 0 ≤ mean A x := div_nonneg (sum_nonneg fun p _ => ha p) hs'.le
  have hmx : 0 < 1 + mean A x := by linarith
  have hc' : mean C x < η := by
    rw [Real.dist_eq,sub_zero] at hx
    exact lt_of_le_of_lt (le_abs_self _) hx
  have hsum : |mean A x - mean B x| ≤ mean C x + η * (1 + mean A x) := by
    change |(∑ p ∈ S,A p) / S.card - (∑ p ∈ S,B p) / S.card| ≤
      (∑ p ∈ S,C p) / S.card + η * (1 + (∑ p ∈ S,A p) / S.card)
    rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hs']
    have he : (∑ p ∈ S, (C p + η * (1 + A p))) / S.card =
        (∑ p ∈ S,C p) / S.card + η * (1 + (∑ p ∈ S,A p) / S.card) := by
      rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
      field_simp
    rw [← he]
    apply div_le_div_of_nonneg_right _ hs'.le
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
    exact sub_le_iff_le_add.mp (le_max_right _ _)
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hmx,div_lt_iff₀ hmx]
  have hη' : η + η = ε := add_halves ε
  nlinarith [mul_nonneg hη.le hma]

end IrregularBaseline

theorem OMA.solution : OMA.R_oeis_a000928_R1_H1_R1_H1_R1.H2 := by
  intro A B ha h L
  let mean := fun (f : ℕ → ℝ) (x : ℕ) =>
    (∑ p ∈ (range (x+1)).filter Nat.Prime, f p) /
      (((range (x+1)).filter Nat.Prime).card : ℝ)
  let R := fun x => (mean A x - mean B x) / (1 + mean A x)
  have hr : Tendsto R atTop (𝓝 0) := IrregularBaseline.relative_mean A B ha h
  have eq (x : ℕ) : R x * (1 + mean A x) = mean A x - mean B x := by
    have hx : 0 ≤ mean A x := div_nonneg (sum_nonneg fun p _ => ha p) (Nat.cast_nonneg _)
    exact div_mul_cancel₀ _ (by linarith)
  change Tendsto (mean A) atTop (𝓝 L) ↔ Tendsto (mean B) atTop (𝓝 L)
  constructor
  · intro hm
    have ht := hm.sub (hr.mul (tendsto_const_nhds (x:=(1:ℝ)) |>.add hm))
    rw [zero_mul,sub_zero] at ht
    exact ht.congr fun x => by rw [eq]; ring
  · intro hm
    have ht := (hm.add hr).div ((tendsto_const_nhds (x:=(1:ℝ))).sub hr) (by norm_num)
    rw [add_zero,sub_zero,div_one] at ht
    refine ht.congr' ?_
    filter_upwards [hr.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx
    change (mean B x + R x) / (1-R x) = mean A x
    apply (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hx))).mpr
    linarith [eq x]

