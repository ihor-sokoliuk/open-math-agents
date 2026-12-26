import OMAReductions.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1
import Mathlib

/-!
# Correlation of signed digits in bases three and four

Credit: @ihor-sokoliuk
The parent positive upper density target is from @Andyi955 in
reductions/Erdos125.erdos_125.variants.zero_lower_positive_upper_density.R1.lean.
The signed-digit weights and removal of the zero displacement refine the generic
energy criterion of @bennybuoy, cited below.
-/

open Filter Finset
open scoped Pointwise Classical

namespace OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R2

/-- Digits 0,1,2 encode −1,0,1. Count only matches of nonzero opposite values.
Only ternary multiplicities above the mean over all 3^k words are tested. -/
def H1 : Prop :=
  let value := fun (b k : ℕ) (w : Fin k → Fin 3) =>
    ((Nat.ofDigits b (List.ofFn fun i => (w i).val) : ℕ) : ℤ) -
      ((Nat.ofDigits b (List.ofFn fun _ : Fin k => 1) : ℕ) : ℤ)
  let weight := fun (k : ℕ) (w : Fin k → Fin 3) =>
    (2 : ℕ) ^ (univ.filter fun i => w i = 1).card
  let overlap := fun k l : ℕ =>
    ∑ u ∈ (univ : Finset (Fin k → Fin 3)).erase (fun _ => 1),
      ∑ v : Fin l → Fin 3, if value 3 k u + value 4 l v = 0 ∧ (2 ^ k) ^ 2 < 3 ^ k * weight k u
        then weight k u * weight l v else 0
  ∃ C : ℕ, ∀ M : ℕ, ∃ k l : ℕ, M ≤ 3 ^ k ∧ 3 ^ k ≤ 4 ^ l ∧ 4 ^ l ≤ 4 * 3 ^ k ∧
    3 ^ k * overlap k l ≤ C * ((2 ^ k) ^ 2 * (2 ^ l) ^ 2)

/-- Exact energy including the contribution of zero displacement. -/
def H2 : Prop :=
  let value := fun (b k : ℕ) (w : Fin k → Fin 3) =>
    ((Nat.ofDigits b (List.ofFn fun i => (w i).val) : ℕ) : ℤ) -
      ((Nat.ofDigits b (List.ofFn fun _ : Fin k => 1) : ℕ) : ℤ)
  let weight := fun (k : ℕ) (w : Fin k → Fin 3) =>
    (2 : ℕ) ^ (univ.filter fun i => w i = 1).card
  let overlap := fun k l : ℕ =>
    ∑ u ∈ (univ : Finset (Fin k → Fin 3)).erase (fun _ => 1),
      ∑ v : Fin l → Fin 3, if value 3 k u + value 4 l v = 0 then weight k u * weight l v else 0
  let block := fun b k : ℕ =>
    univ.image (fun x : Fin k → Fin 2 => Nat.ofDigits b (List.ofFn fun i => (x i).val))
  ∀ k l, addEnergy (block 3 k) (block 4 l) = 2 ^ k * 2 ^ l + overlap k l ∧
    (∑ v : Fin l → Fin 3, weight l v) = (2 ^ l) ^ 2

lemma word_injective {b k t : ℕ} (hb : 1 < b) (ht : t ≤ b) :
    Function.Injective (fun w : Fin k → Fin t => Nat.ofDigits b (List.ofFn fun i => (w i).val)) := by
  have hr (w : Fin k → Fin t) : ∀ d ∈ List.ofFn (fun i => (w i).val), d < b := by
    intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact lt_of_lt_of_le (w i).isLt ht
  intro x y h
  have he := Nat.ofDigits_inj_of_len_eq hb (by simp) (hr x) (hr y) h
  have hxy : (fun i => (x i).val) = fun i => (y i).val := List.ofFn_injective he
  exact funext (fun i => Fin.ext (congrFun hxy i))

lemma digit_allowed (b : ℕ) (hb : 1 < b) (L : List ℕ) (hL : ∀ d ∈ L, d ≤ 1) :
    (Nat.digits b (Nat.ofDigits b L)).toFinset ⊆ ({0, 1} : Finset ℕ) := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have hd := hL d (by simp)
    rw [Nat.ofDigits_cons]
    by_cases hz : d ≠ 0 ∨ Nat.ofDigits b L ≠ 0
    · rw [Nat.digits_add b hb d _ (by omega) hz, List.toFinset_cons, insert_subset_iff]
      exact ⟨by simp; omega, ih (fun i hi => hL i (by simp [hi]))⟩
    · push Not at hz
      simp [hz.1, hz.2]

lemma block_data (b k : ℕ) (hb : 1 < b) :
    let S := univ.image (fun x : Fin k → Fin 2 => Nat.ofDigits b (List.ofFn fun i => (x i).val))
    S.card = 2 ^ k ∧ ∀ n ∈ S, n < b ^ k ∧
      (Nat.digits b n).toFinset ⊆ ({0, 1} : Finset ℕ) := by
  refine ⟨?_, ?_⟩
  · rw [card_image_of_injective _ (word_injective hb hb)]
    simp
  · intro n hn
    obtain ⟨w, _, rfl⟩ := mem_image.mp hn
    have hr : ∀ d ∈ List.ofFn (fun i => (w i).val), d ≤ 1 := by
      intro d hd
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      exact Nat.le_of_lt_succ (w i).isLt
    refine ⟨?_, digit_allowed _ hb _ hr⟩
    simpa using Nat.ofDigits_lt_base_pow_length hb (fun d hd => lt_of_le_of_lt (hr d hd) hb)

lemma value_injective (b k : ℕ) (hb : 3 ≤ b) :
    Function.Injective (fun w : Fin k → Fin 3 =>
      ((Nat.ofDigits b (List.ofFn fun i => (w i).val) : ℕ) : ℤ) -
      ((Nat.ofDigits b (List.ofFn fun _ : Fin k => 1) : ℕ) : ℤ)) := by
  intro x y h
  apply OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R2.word_injective (b := b) (by omega) hb
  exact_mod_cast sub_left_inj.mp h

/-- Below the average ternary multiplicity threshold there is an unconditional
bound, since each word on the other side can match at most one ternary word. -/
lemma truncate {α β : Type} (S : Finset α) (T : Finset β)
    (U : α → ℤ) (V : β → ℤ) (W : α → ℕ) (Z : β → ℕ)
    (A B : ℕ) (hi : Function.Injective U) :
    B * (∑ u ∈ S, ∑ v ∈ T, if U u + V v = 0 then W u * Z v else 0) ≤
      A * (∑ v ∈ T, Z v) + B * (∑ u ∈ S, ∑ v ∈ T,
        if U u + V v = 0 ∧ A < B * W u then W u * Z v else 0) := by
  conv_lhs => rhs; rw [sum_comm]
  conv_rhs => rhs; rhs; rw [sum_comm]
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum (fun v hv => ?_)
  by_cases hm : ∃ u ∈ S, U u + V v = 0
  · obtain ⟨u, hu, he⟩ := hm
    have hne (i) (_ : i ∈ S) (h : i ≠ u) : U i + V v ≠ 0 :=
      fun hh => h (hi (add_right_cancel (hh.trans he.symm)))
    rw [sum_eq_single_of_mem u hu (fun i h h' => if_neg (hne i h h')),
      sum_eq_single_of_mem u hu (fun i h h' => if_neg (fun ht => hne i h h' ht.1)),
      if_pos he]
    by_cases h : A < B * W u
    · rw [if_pos ⟨he, h⟩]
      exact Nat.le_add_left _ _
    · rw [if_neg (fun ht => h ht.2), mul_zero, add_zero, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (le_of_not_gt h)
  · push Not at hm
    rw [sum_eq_zero (fun i hi => if_neg (hm i hi)), mul_zero]
    exact Nat.zero_le _

lemma size_bound (k l : ℕ) (h : 3 ^ k ≤ 4 ^ l) : 3 ^ k ≤ 2 ^ k * 2 ^ l := by
  have hs : (3 ^ k : ℕ) ^ 2 ≤ (2 ^ k * 2 ^ l) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm k 2, mul_comm l 2,
      pow_mul, pow_mul, pow_mul]
    calc
      (3 ^ 2 : ℕ) ^ k ≤ (4 * 3) ^ k := Nat.pow_le_pow_left (by decide) _
      _ = 4 ^ k * 3 ^ k := mul_pow _ _ _
      _ ≤ 4 ^ k * 4 ^ l := Nat.mul_le_mul_left _ h
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hs

-- Credit: @bennybuoy for the energy-to-cardinality argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5bd1270f60018fa93f3cf637a77bae201f4f77ef/reductions/Erdos125.erdos_125.variants.zero_lower_positive_upper_density.R1.H2.R1.H2.R1.lean
lemma coverage (k l C W : ℕ) (A B : Finset ℕ) (ha : A.card = 2 ^ k) (hb : B.card = 2 ^ l)
    (hlo : 3 ^ k ≤ 4 ^ l) (hhi : 4 ^ l ≤ 4 * 3 ^ k)
    (he : addEnergy A B = 2 ^ k * 2 ^ l + W)
    (hw : 3 ^ k * W ≤ C * ((2 ^ k) ^ 2 * (2 ^ l) ^ 2)) :
    3 ^ k + 4 ^ l ≤ 5 * (C + 1) * (A + B).card := by
  let P := (2 ^ k) ^ 2 * (2 ^ l) ^ 2
  have hcs := le_card_add_mul_addEnergy A B
  rw [ha, hb] at hcs
  have hdiag : 3 ^ k * (2 ^ k * 2 ^ l) ≤ P := by
    refine (Nat.mul_le_mul_right _ (size_bound k l hlo)).trans_eq ?_
    dsimp [P]
    ring
  have hE : (3 ^ k + 4 ^ l) * addEnergy A B ≤ 5 * (C + 1) * P := by
    rw [he]
    calc
      _ ≤ 5 * 3 ^ k * (2 ^ k * 2 ^ l + W) := Nat.mul_le_mul_right _ (by omega)
      _ = 5 * (3 ^ k * (2 ^ k * 2 ^ l) + 3 ^ k * W) := by ring
      _ ≤ 5 * (P + C * P) := Nat.mul_le_mul_left _ (Nat.add_le_add hdiag hw)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < P by unfold P; positivity)
  calc
    _ ≤ (3 ^ k + 4 ^ l) * ((A + B).card * addEnergy A B) := Nat.mul_le_mul_left _ hcs
    _ = (A + B).card * ((3 ^ k + 4 ^ l) * addEnergy A B) := mul_left_comm _ _ _
    _ ≤ (A + B).card * (5 * (C + 1) * P) := Nat.mul_le_mul_left _ hE
    _ = _ := by ring

-- Adapted limsup argument from the merged reduction
-- reductions/Erdos125.erdos_125.variants.zero_lower_positive_upper_density.R1.H2.R1.lean
theorem main : H1 → H2 → OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1.H2 := by
  intro h henergy
  obtain ⟨C, h⟩ := h
  let value := fun (b k : ℕ) (w : Fin k → Fin 3) =>
    ((Nat.ofDigits b (List.ofFn fun i => (w i).val) : ℕ) : ℤ) -
      ((Nat.ofDigits b (List.ofFn fun _ : Fin k => 1) : ℕ) : ℤ)
  let weight := fun (k : ℕ) (w : Fin k → Fin 3) =>
    (2 : ℕ) ^ (univ.filter fun i => w i = 1).card
  let c := 5 * (C + 1 + 1)
  have hc : 0 < c := by unfold c; positivity
  let A : Set ℕ := {x : ℕ | (Nat.digits 3 x).toFinset ⊆ ({0, 1} : Finset ℕ)}
  let B : Set ℕ := {x : ℕ | (Nat.digits 4 x).toFinset ⊆ ({0, 1} : Finset ℕ)}
  change 0 < (A + B).upperDensity
  have hfreq : ∃ᶠ N in atTop, (1 : ℝ) / (c : ℝ) ≤ (A + B).partialDensity Set.univ N := by
    rw [Filter.frequently_atTop]
    intro M
    obtain ⟨k, l, hk, hlo, hhi, hw⟩ := h M
    let N : ℕ := 3 ^ k + 4 ^ l
    have hN : 0 < N := by unfold N; positivity
    refine ⟨N, hk.trans (Nat.le_add_right _ _), ?_⟩
    let S := univ.image (fun x : Fin k → Fin 2 => Nat.ofDigits 3 (List.ofFn fun i => (x i).val))
    let T := univ.image (fun x : Fin l → Fin 2 => Nat.ofDigits 4 (List.ofFn fun i => (x i).val))
    obtain ⟨ha, hS⟩ := block_data 3 k (by decide)
    obtain ⟨hb, hT⟩ := block_data 4 l (by decide)
    have hlt := truncate ((univ : Finset (Fin k → Fin 3)).erase (fun _ => 1))
      univ (value 3 k) (value 4 l) (weight k) (weight l) ((2 ^ k) ^ 2) (3 ^ k)
      (value_injective 3 k (by decide))
    have hmass : (∑ v, weight l v) = (2 ^ l) ^ 2 := (henergy k l).2
    rw [hmass] at hlt
    have hcov : N ≤ c * (S + T).card := by
      apply coverage k l (C + 1) _ S T ha hb hlo hhi (henergy k l).1
      exact hlt.trans ((Nat.add_le_add_left hw _).trans_eq (by ring))
    have hsub : (↑(S + T) : Set ℕ) ⊆ ((A + B) ∩ Set.univ) ∩ Set.Iio N := by
      intro n hn
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (Finset.mem_coe.mp hn)
      exact ⟨⟨⟨x, (hS x hx).2, y, (hT y hy).2, rfl⟩, Set.mem_univ _⟩,
        Nat.add_lt_add (hS x hx).1 (hT y hy).1⟩
    have hcard := Set.ncard_le_ncard hsub ((Set.finite_Iio N).subset Set.inter_subset_right)
    rw [Set.ncard_coe_finset] at hcard
    have hden : (Set.univ ∩ Set.Iio N).ncard = N := by
      rw [Set.univ_inter, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
    rw [Set.partialDensity, hden, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast hcov.trans (Nat.mul_le_mul_left c hcard)
  exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (c : ℝ))
    (le_limsup_of_frequently_le hfreq (isBoundedUnder_of ⟨1, Set.partialDensity_le_one _ _⟩))

end OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R2

