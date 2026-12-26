import OMAReductions.R_arxiv_2604_14639_R1_H3_R3_H2_R2
import Mathlib

/-!
# Stabilization of finite power-sum comparisons

At each base n+1 the remaining smaller powers total less than a
single copy of (n+1)^l. Equal multiplicities therefore cancel, and
unequal multiplicities settle the comparison. Zeros never contribute.
-/
-- Credit: @ihor-sokoliuk

open Finset

private theorem growth (n t : ℕ) :
    (n + (t + 1)) * n ^ t ≤ (n + 1) ^ (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ ≤ (n + (t + 1)) * n ^ t * (n + 1) := by
        rw [pow_succ n]
        nlinarith [Nat.zero_le ((t + 1) * n ^ t)]
      _ ≤ _ := by
        rw [pow_succ (n + 1) (t + 1)]
        exact Nat.mul_le_mul_right _ ih

private theorem small_total {α : Type} {S : Finset α} {f : α → ℕ} {n l : ℕ}
    (hl : 0 < l) (total : (∑ i ∈ S, f i) ≤ l) (top : ∀ i ∈ S, f i ≤ n) :
    (∑ i ∈ S, f i ^ l) < (n + 1) ^ l := by
  by_cases h : n = 0
  · have zero : ∀ i ∈ S, f i ^ l = 0 := fun i hi => by
      have hzero : f i ≤ 0 := by simpa only [h] using top i hi
      rw [Nat.eq_zero_of_le_zero hzero, zero_pow hl.ne']
    rw [sum_eq_zero zero]
    positivity
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  calc
    _ ≤ ∑ i ∈ S, f i * n ^ t := by
      apply sum_le_sum
      intro i hi
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (top i hi) _)
    _ = (∑ i ∈ S, f i) * n ^ t := (sum_mul _ _ _).symm
    _ < (n + (t + 1)) * n ^ t :=
      Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (Nat.pos_of_ne_zero h) _)
    _ ≤ (n + 1) ^ (t + 1) := growth n t

private theorem compare_digits {a b u v w : ℕ} (hu : u < w) (hv : v < w) :
    a * w + u < b * w + v ↔ a < b ∨ (a = b ∧ u < v) := by
  rcases lt_trichotomy a b with lt | eq | gt
  · have h := Nat.mul_le_mul_right w (show a + 1 ≤ b from lt)
    rw [add_mul, one_mul] at h
    omega
  · subst b
    omega
  · have h := Nat.mul_le_mul_right w (show b + 1 ≤ a from gt)
    rw [add_mul, one_mul] at h
    omega

private theorem peel {α : Type} (S : Finset α) (f : α → ℕ) (n l : ℕ) :
    (∑ i ∈ S, f i ^ l) =
      (S.filter (fun i => f i = n)).card * n ^ l +
      ∑ i ∈ S with f i ≠ n, f i ^ l := by
  rw [← sum_filter_add_sum_filter_not S (fun i => f i = n)]
  congr 1
  calc
    _ = ∑ _i ∈ S with f _i = n, n ^ l := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = _ := by simp

private theorem stable_at {α β : Type} (n : ℕ) (S : Finset α) (T : Finset β)
    (f : α → ℕ) (g : β → ℕ) (B l : ℕ) (hb : 0 < B) (hl : B ≤ l)
    (sf : (∑ i ∈ S, f i) ≤ B) (tg : (∑ i ∈ T, g i) ≤ B)
    (hf : ∀ i ∈ S, f i ≤ n) (hg : ∀ i ∈ T, g i ≤ n) :
    ((∑ i ∈ S, f i ^ l) < ∑ i ∈ T, g i ^ l) ↔
    ((∑ i ∈ S, f i ^ B) < ∑ i ∈ T, g i ^ B) := by
  have pl := hb.trans_le hl
  induction n generalizing S T with
  | zero =>
    have zeroF (e : ℕ) (he : 0 < e) : (∑ i ∈ S, f i ^ e) = 0 := by
      exact sum_eq_zero fun i hi => by rw [Nat.eq_zero_of_le_zero (hf i hi), zero_pow he.ne']
    have zeroG (e : ℕ) (he : 0 < e) : (∑ i ∈ T, g i ^ e) = 0 := by
      exact sum_eq_zero fun i hi => by rw [Nat.eq_zero_of_le_zero (hg i hi), zero_pow he.ne']
    rw [zeroF l pl, zeroF B hb, zeroG l pl, zeroG B hb]
  | succ n ih =>
    let A := S.filter fun i => f i ≠ n + 1
    let D := T.filter fun i => g i ≠ n + 1
    have sa : (∑ i ∈ A, f i) ≤ B :=
      (sum_le_sum_of_subset (filter_subset _ _)).trans sf
    have td : (∑ i ∈ D, g i) ≤ B :=
      (sum_le_sum_of_subset (filter_subset _ _)).trans tg
    have fa : ∀ i ∈ A, f i ≤ n := by
      intro i hi
      obtain ⟨hi, hne⟩ := mem_filter.mp hi
      have := hf i hi
      omega
    have gd : ∀ i ∈ D, g i ≤ n := by
      intro i hi
      obtain ⟨hi, hne⟩ := mem_filter.mp hi
      have := hg i hi
      omega
    rw [peel S f (n + 1) l, peel T g (n + 1) l, peel S f (n + 1) B, peel T g (n + 1) B,
      compare_digits (small_total pl (sa.trans hl) fa) (small_total pl (td.trans hl) gd),
      compare_digits (small_total hb sa fa) (small_total hb td gd)]
    exact or_congr Iff.rfl (and_congr Iff.rfl (ih A D sa td fa gd))

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R3_H2_R2.H2 := by
  intro α β S T f g B l hb hl sf tg
  apply stable_at B S T f g B l hb hl sf tg
  · exact fun i hi => (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hi).trans sf
  · exact fun i hi => (single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hi).trans tg

