import OMAReductions.R_oeis_a000928_R1_H1_R1
import Mathlib

/-!
# Constant weights for centered irregularity moments

Credit: @ihor-sokoliuk

Center each divisibility indicator by 1/p. In H1 the averaged centered
products have fixed weights, independent of p and of the index set size.
The replacement of the exact completion weights is justified relative
to the nonnegative target moment itself, without any independence or
boundedness assumption. H2 is a prime-average perturbation principle.
-/

open Finset Filter
open scoped Topology

namespace OMA.R_oeis_a000928_R1_H1_R1_H1_R1

/-- The single open input is cancellation of a fixed linear combination.
No separate cancellation for individual degrees is imposed. -/
def H1 : Prop :=
  ∀ r : ℕ, 0 < r → Even r →
    Tendsto (fun x : ℕ =>
      (∑ p ∈ (range (x+1)).filter Nat.Prime,
        ∑ j ∈ range r,
          ((1/2 : ℝ) ^ (r-(j+1)) / ((r-(j+1)).factorial : ℝ)) *
          (∑ U ∈ ((Icc 2 (p-3)).filter Even).powersetCard (j+1),
            ∏ k ∈ U, ((if (p : ℤ) ∣ (bernoulli k).num then (1 : ℝ) else 0) - 1/(p : ℝ)))) /
        (((range (x+1)).filter Nat.Prime).card : ℝ))
      atTop (𝓝 0)

/-- A relative perturbation does not change the finite limit of prime means,
in either direction, even when no pointwise bound is available on A. -/
def H2 : Prop :=
  ∀ (A B : ℕ → ℝ), (∀ p, 0 ≤ A p) →
    Tendsto (fun p => (A p - B p) / (1 + A p)) atTop (𝓝 0) →
    ∀ L : ℝ,
    (Tendsto (fun x : ℕ => (∑ p ∈ (range (x+1)).filter Nat.Prime, A p) /
      (((range (x+1)).filter Nat.Prime).card : ℝ)) atTop (𝓝 L) ↔
    Tendsto (fun x : ℕ => (∑ p ∈ (range (x+1)).filter Nat.Prime, B p) /
      (((range (x+1)).filter Nat.Prime).card : ℝ)) atTop (𝓝 L))

/-- Expand every r-fold product, group the active subset U by its size j
and count the r-element supersets of each U exactly. -/
lemma shift {α : Type} [DecidableEq α] (S : Finset α) (f : α → ℝ) (b : ℝ) (r : ℕ) :
    (∑ T ∈ S.powersetCard r, ∏ i ∈ T, (f i + b)) =
      ∑ j ∈ range (r+1),
        (((S.card - j).choose (r-j) : ℝ) * b ^ (r-j)) *
          (∑ U ∈ S.powersetCard j, ∏ i ∈ U, f i) := by
  have term (T : Finset α) (ht : T ∈ S.powersetCard r) :
      (∏ i ∈ T, (f i + b)) =
        ∑ j ∈ range (r+1), ∑ U ∈ S.powersetCard j,
          if U ⊆ T then b ^ (r-j) * ∏ i ∈ U, f i else 0 := by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    rw [prod_add f (fun _ => b), sum_powerset, hc]
    refine sum_congr rfl fun j _ => ?_
    have he : (S.powersetCard j).filter (· ⊆ T) = T.powersetCard j := by
      ext U
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans hs,h.2⟩,h.1⟩⟩
    rw [← sum_filter,he]
    refine sum_congr rfl fun U hu => ?_
    obtain ⟨hu',huj⟩ := mem_powersetCard.mp hu
    rw [prod_const,card_sdiff_of_subset hu',hc,huj,mul_comm]
  rw [sum_congr rfl term, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun U hu => ?_
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  have hjr := mem_range.mp hj
  rw [← sum_filter,sum_const,nsmul_eq_mul,
    card_filter_powersetCard_subset U S r hs (by omega),hc,mul_assoc]

/-- The comparison holds uniformly over the unknown index. -/
lemma lower_choose {j r : ℕ} (hj : j ≤ r) (n : ℕ) :
    (n.choose j : ℝ) ≤ (r.choose j : ℝ) * (1 + (n.choose r : ℝ)) := by
  have h : n.choose j ≤ r.choose j * (1 + n.choose r) := by
    rw [mul_add,mul_one]
    rcases le_total n r with h | h
    · exact (Nat.choose_le_choose j h).trans (Nat.le_add_right _ _)
    · rw [mul_comm (r.choose j), Nat.choose_mul hj]
      have hp : 0 < (n-j).choose (r-j) := Nat.choose_pos (by omega)
      exact (Nat.le_mul_of_pos_right _ hp).trans (Nat.le_add_left _ _)
  exact_mod_cast h

-- Credit: @i-qedaudit
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fb0f6d227202f1c09580199866a508570c2cd4b/reductions/oeis-a000928.R1.H1.R2.lean (via LTS Wiki)
lemma even_indices_count (n : ℕ) : ((Icc 2 n).filter Even).card=n/2 := by
  have eq : (Icc 2 n).filter Even = (range (n/2)).image (fun j => 2*(j+1)) := by
    ext k
    simp only [mem_filter,mem_Icc,mem_image,mem_range]
    constructor
    · rintro ⟨⟨lo,hi⟩,j,rfl⟩
      exact ⟨j-1,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨by omega,by omega⟩,⟨j+1,by omega⟩⟩
  rw [eq,card_image_of_injective _ (fun i j eq => by omega),card_range]

lemma subsets_satisfying {α : Type*} [DecidableEq α] (S : Finset α) (P : α → Prop)
    [DecidablePred P] (r : ℕ) :
    (S.powersetCard r).filter (fun T => ∀ i∈T, P i) = (S.filter P).powersetCard r := by
  ext T
  simp only [mem_filter,mem_powersetCard,subset_iff]
  aesop

lemma indicator_tuples {α : Type*} [DecidableEq α] (S : Finset α) (P : α → Prop)
    [DecidablePred P] (r : ℕ) :
    (∑ T ∈ S.powersetCard r, if ∀ i∈T, P i then (1:ℝ) else 0) =
      (((S.filter P).card.choose r:ℕ):ℝ) := by
  rw [← Finset.sum_filter,subsets_satisfying]
  simp

lemma indicator_product {α : Type*} [DecidableEq α] (S : Finset α)
    (P : α → Prop) [DecidablePred P] (r : ℕ) :
    (∑ T ∈ S.powersetCard r, ∏ i ∈ T, if P i then (1:ℝ) else 0) =
      ((S.filter P).card.choose r:ℝ) := by
  rw [← indicator_tuples]
  refine sum_congr rfl fun T _ => ?_
  split
  · rename_i h
    exact prod_eq_one (fun i hi => if_pos (h i hi))
  · rename_i h
    push Not at h
    obtain ⟨i,hi,hn⟩ := h
    exact prod_eq_zero hi (if_neg hn)

/-- Completion weights allow an offset for the indices already used. -/
-- Credit: @i-qedaudit
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fb0f6d227202f1c09580199866a508570c2cd4b/reductions/oeis-a000928.R1.H1.R2.lean (via LTS Wiki)
lemma index_ratio (i : ℕ) :
    Tendsto (fun n : ℕ => (((n-3)/2-i : ℕ):ℝ)/(n:ℝ)) atTop (𝓝 (1/2:ℝ)) := by
  have small := tendsto_const_div_atTop_nhds_zero_nat ((i:ℝ)+2)
  have lower : Tendsto (fun n : ℕ => (1/2:ℝ)-((i:ℝ)+2)/n) atTop (𝓝 (1/2:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(1/2:ℝ))).sub small
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have pos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    have H : (n:ℝ) ≤ 2*(((n-3)/2-i : ℕ):ℝ)+2*(i:ℝ)+4 := by
      exact_mod_cast (by omega : n≤2*((n-3)/2-i)+2*i+4)
    apply (le_div_iff₀ pos).mpr
    field_simp [pos.ne']
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have pos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    have H : 2*(((n-3)/2-i : ℕ):ℝ) ≤ n := by
      exact_mod_cast (by omega : 2*((n-3)/2-i)≤n)
    apply (div_le_iff₀ pos).mpr
    linarith

-- Credit: @i-qedaudit
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fb0f6d227202f1c09580199866a508570c2cd4b/reductions/oeis-a000928.R1.H1.R2.lean (via LTS Wiki)
lemma completion_limit (j r : ℕ) :
    Tendsto (fun n : ℕ => ((((n-3)/2-j).choose r:ℕ):ℝ)/(n:ℝ)^r)
      atTop (𝓝 ((1/2:ℝ)^r/(r.factorial:ℝ))) := by
  have prodlim := tendsto_finsetProd (range r) (fun i _ => index_ratio (j+i))
  have divided := prodlim.div_const (r.factorial:ℝ)
  simp only [prod_const,card_range] at divided
  refine divided.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  change (∏ i ∈ range r, (((n-3)/2-(j+i) : ℕ):ℝ)/(n:ℝ))/(r.factorial:ℝ) = _
  simp_rw [← Nat.sub_sub]
  rw [prod_div_distrib,prod_const,card_range,← Nat.cast_prod,← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have hr : (r.factorial:ℝ)≠0 := by exact_mod_cast r.factorial_ne_zero
  have hpos : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
  field_simp

/-- A vanishing scalar may multiply a centered product sum of any degree
up to r. Expand the centered products back in the ordinary moments.
All resulting lower binomial counts are controlled by 1 + choose(I,r). -/
lemma centered_small (I : ℕ → ℕ) (C : ℕ → ℝ) {j r : ℕ} (hj : j ≤ r)
    (hex : ∀ p, C p = ∑ k ∈ range (j+1),
      ((((p-3)/2-k).choose (j-k) : ℝ) * (-(1/(p:ℝ))) ^ (j-k)) *
        (I p).choose k)
    (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun p => d p * C p / (1 + ((I p).choose r:ℝ))) atTop (𝓝 0) := by
  let g := fun (k p : ℕ) =>
    d p * ((((p-3)/2-k).choose (j-k) : ℝ) * (-(1/(p:ℝ))) ^ (j-k)) *
      (I p).choose k / (1 + ((I p).choose r:ℝ))
  have hterm (k : ℕ) (hk : k ∈ range (j+1)) :
      Tendsto (g k) atTop (𝓝 0) := by
    have hkr : k ≤ r := (Nat.le_of_lt_succ (mem_range.mp hk)).trans hj
    let w := fun p => ((I p).choose k:ℝ) / (1 + ((I p).choose r:ℝ))
    have hw : ∀ᶠ p in atTop, |w p| ≤ (r.choose k : ℝ) := by
      filter_upwards with p
      unfold w
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_iff₀ (by positivity)).mpr (lower_choose hkr _)
    have hz := (hd.mul (completion_limit k (j-k))).mul_const ((-1:ℝ)^(j-k))
    rw [zero_mul,zero_mul] at hz
    refine (bdd_le_mul_tendsto_zero' _ hw hz).congr fun p => ?_
    dsimp [w,g]
    conv_rhs => rw [neg_pow,div_pow,one_pow]
    ring
  have hsum := tendsto_finsetSum (range (j+1)) hterm
  simp only [sum_const_zero] at hsum
  refine hsum.congr fun p => ?_
  dsimp [g]
  rw [hex, mul_sum, Finset.sum_div]
  simp only [mul_assoc]

/-- Freeze all the completion weights at their limits. The estimate
is relative to the original moment, so it does not assume convergence. -/
lemma freeze (I : ℕ → ℕ) (C : ℕ → ℕ → ℝ) (r : ℕ)
    (hex : ∀ j p, C j p = ∑ k ∈ range (j+1),
      ((((p-3)/2-k).choose (j-k) : ℝ) * (-(1/(p:ℝ))) ^ (j-k)) *
        (I p).choose k)
    (hu : ∀ p, ((I p).choose r : ℝ) = ∑ j ∈ range (r+1),
      (((((p-3)/2-j).choose (r-j)):ℝ)/(p:ℝ)^(r-j)) * C j p) :
    Tendsto (fun p => (((I p).choose r : ℝ) -
      ∑ j ∈ range (r+1), ((1/2:ℝ)^(r-j)/((r-j).factorial:ℝ)) * C j p) /
      (1 + ((I p).choose r : ℝ))) atTop (𝓝 0) := by
  let D := fun (j p : ℕ) => (((((p-3)/2-j).choose (r-j)):ℝ)/(p:ℝ)^(r-j)) -
      ((1/2:ℝ)^(r-j)/((r-j).factorial:ℝ))
  have hterm (j : ℕ) (hj : j ∈ range (r+1)) :
      Tendsto (fun p => D j p * C j p / (1 + ((I p).choose r:ℝ))) atTop (𝓝 0) := by
    apply centered_small I _ (Nat.le_of_lt_succ (mem_range.mp hj)) (hex j)
    simpa [D] using (completion_limit j (r-j)).sub_const ((1/2:ℝ)^(r-j)/((r-j).factorial:ℝ))
  have hsum := tendsto_finsetSum (range (r+1)) hterm
  simp only [sum_const_zero] at hsum
  refine hsum.congr fun p => ?_
  dsimp [D]
  rw [← Finset.sum_div]
  conv_rhs =>
    lhs
    lhs
    rw [hu p]
  simp only [sub_mul,sum_sub_distrib]

/-- The independent benchmark itself, averaged over primes. -/
lemma baseline (stable : H2) (r : ℕ) :
    Tendsto (fun x : ℕ => (∑ p ∈ (range (x+1)).filter Nat.Prime,
      (((((Icc 2 (p-3)).filter Even).card.choose r : ℕ) : ℝ)/(p:ℝ)^r)) /
      (((range (x+1)).filter Nat.Prime).card : ℝ))
      atTop (𝓝 ((1/2:ℝ)^r/(r.factorial:ℝ))) := by
  let L := (1/2:ℝ)^r/(r.factorial:ℝ)
  let F := fun p : ℕ => (((((Icc 2 (p-3)).filter Even).card.choose r : ℕ) : ℝ)/(p:ℝ)^r)
  have hF : Tendsto F atTop (𝓝 L) := by
    simpa only [F,L,even_indices_count, Nat.sub_zero] using completion_limit 0 r
  have hr : Tendsto (fun p => (L - F p)/(1 + L)) atTop (𝓝 0) := by
    simpa only [sub_self, zero_div] using (tendsto_const_nhds (x:=L) |>.sub hF).div_const (1+L)
  apply (stable (fun _ => L) F (fun _ => by unfold L; positivity) hr L).mp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hs : 0 < ((range (x+1)).filter Nat.Prime).card :=
    card_pos.mpr ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩
  rw [sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

/-- An arbitrary family of predicates. Centering and
undoing the centering both use the same finite expansion. -/
lemma test_iff (stable : H2) (r : ℕ)
    (S : ℕ → Finset ℕ) (hs : ∀ p, (S p).card = (p-3)/2)
    (P : ℕ → ℕ → Prop) [∀ p, DecidablePred (P p)] :
    (Tendsto (fun x : ℕ =>
      (∑ p ∈ (range (x+1)).filter Nat.Prime, (((S p).filter (P p)).card.choose r:ℝ)) /
        (((range (x+1)).filter Nat.Prime).card : ℝ))
      atTop (𝓝 ((1/2 : ℝ) ^ r / (r.factorial:ℝ))) ↔
    Tendsto (fun x : ℕ =>
      (∑ p ∈ (range (x+1)).filter Nat.Prime,
        ∑ j ∈ range r, ((1/2 : ℝ) ^ (r-(j+1)) / ((r-(j+1)).factorial : ℝ)) *
          (∑ U ∈ (S p).powersetCard (j+1),
            ∏ k ∈ U, ((if P p k then (1 : ℝ) else 0) - 1/(p : ℝ)))) /
        (((range (x+1)).filter Nat.Prime).card : ℝ))
      atTop (𝓝 0)) := by
  let I := fun p => ((S p).filter (P p)).card
  let C := fun j p => ∑ U ∈ (S p).powersetCard j,
    ∏ k ∈ U, ((if P p k then (1:ℝ) else 0) - 1/(p:ℝ))
  let c := fun j => (1/2:ℝ)^j / (j.factorial:ℝ)
  let A := fun p => ((I p).choose r : ℝ)
  let B := fun p => ∑ j ∈ range (r+1), c (r-j) * C j p
  let Y := fun p => ∑ j ∈ range r, c (r-(j+1)) * C (j+1) p
  let mean := fun (f : ℕ → ℝ) (x : ℕ) => (∑ p ∈ (range (x+1)).filter Nat.Prime, f p) /
    (((range (x+1)).filter Nat.Prime).card : ℝ)
  have hrel : Tendsto (fun p => (A p - B p)/(1 + A p)) atTop (𝓝 0) := by
    apply freeze I C r
    · intro j p
      have h := shift (S p) (fun k => if P p k then (1:ℝ) else 0) (-(1/(p:ℝ))) j
      simp_rw [hs,indicator_product] at h
      simpa only [C,sub_eq_add_neg,I] using h
    · intro p
      have h := shift (S p) (fun k => (if P p k then (1:ℝ) else 0) - 1/(p:ℝ)) (1/(p:ℝ)) r
      simp_rw [sub_add_cancel,indicator_product,hs,div_pow,one_pow,← div_eq_mul_one_div] at h
      exact h
  change Tendsto (mean A) atTop (𝓝 (c r)) ↔ Tendsto (mean Y) atTop (𝓝 0)
  have hmean : Tendsto (mean A) atTop (𝓝 (c r)) ↔ Tendsto (mean B) atTop (𝓝 (c r)) :=
    stable A B (fun _ => Nat.cast_nonneg _) hrel (c r)
  rw [hmean]
  have he : ∀ᶠ x in atTop, mean B x = mean Y x + c r := by
    have hB (p : ℕ) : B p = Y p + c r := by
      unfold B Y
      rw [sum_range_succ']
      simp [C]
    filter_upwards [eventually_ge_atTop 2] with x hx
    have hs' : 0 < ((range (x+1)).filter Nat.Prime).card :=
      card_pos.mpr ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩
    unfold mean
    simp_rw [hB]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ (by positivity)]
  constructor
  · intro h
    have ht := h.sub_const (c r)
    rw [sub_self] at ht
    refine ht.congr' ?_
    filter_upwards [he] with x hx
    rw [hx,add_sub_cancel_right]
  · intro h
    have ht := h.add_const (c r)
    rw [zero_add] at ht
    exact ht.congr' (he.mono fun _ hx => hx.symm)

lemma equivalence (h : H2) : OMA.R_oeis_a000928_R1_H1_R1.H1 ↔ H1 := by
  have transfer (r : ℕ) := test_iff h r
    (fun p => (Icc 2 (p-3)).filter Even) (fun p => even_indices_count _)
    (fun p k => (p:ℤ) ∣ (bernoulli k).num)
  simp only [filter_filter] at transfer
  constructor
  · exact fun ht r hr he => (transfer r).mp (ht r hr he)
  · exact fun ht r hr he => (transfer r).mpr (ht r hr he)

theorem main : H1 → H2 → OMA.R_oeis_a000928_R1_H1_R1.H1 :=
  fun h stable => (equivalence stable).mpr h

end OMA.R_oeis_a000928_R1_H1_R1_H1_R1

