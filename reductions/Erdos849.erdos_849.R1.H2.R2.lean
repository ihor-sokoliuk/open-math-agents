import OMAReductions.R_Erdos849_erdos_849_R1

/-! A finite coefficient search for each row threshold, and a complementary descent restricted to coefficients with many distinct prime factors. Credit: @ihor-sokoliuk. -/
namespace OMA.R_Erdos849_erdos_849_R1_H2_R2
open Finset

theorem coefficient_bound {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    n.choose k ≤ n ^ (n.choose k).primeFactors.card := by
  let a := n.choose k
  have hpos : a ≠ 0 := Nat.choose_ne_zero hk
  calc
    a = ∏ p ∈ a.primeFactors, p ^ a.factorization p :=
      (Nat.prod_factorization_pow_eq_self hpos).symm
    _ ≤ ∏ _p ∈ a.primeFactors, n := by
      apply prod_le_prod' 
      exact fun p _ => Nat.pow_factorization_choose_le hn
    _ = _ := by simp [a]

private theorem column_mono {n i j : ℕ} (hij : i ≤ j) (hj : 2*j ≤ n) :
    n.choose i ≤ n.choose j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem row_unique {i j k : ℕ} (hk : 1 ≤ k) (hi : 2*k ≤ i) (hj : 2*k ≤ j)
    (he : i.choose k = j.choose k) : i=j := by
  have strict {u v : ℕ} (hu : k ≤ u) (huv : u < v) : u.choose k < v.choose k := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hpos := Nat.choose_pos (show t ≤ u by omega)
    have step := Nat.choose_succ_succ u t
    exact (show u.choose t.succ < u.succ.choose t.succ by omega).trans_le
      (Nat.choose_le_choose _ huv)
  rcases lt_trichotomy i j with h|h|h
  · have := strict (by omega : k ≤ i) h; omega
  · exact h
  · have := strict (by omega : k ≤ j) h; omega

/-- A column beyond the number of prime divisors forces an explicit bound on its row. -/
theorem high_column_bound {n k t : ℕ} (htk : t < k) (hkn : 2*k ≤ n)
    (hp : (n.choose k).primeFactors.card ≤ t) :
    n ≤ 2^(t+1) * (t+1).factorial := by
  have hn : 0 < n := by omega
  have hcoeff := (coefficient_bound (k:=k) hn (by omega)).trans (Nat.pow_le_pow_right hn hp)
  have hc := column_mono (n:=n) (by omega : t+1 ≤ k) hkn
  have hdesc := n.pow_sub_le_descFactorial (t+1)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have hl : n ≤ 2*(n+1-(t+1)) := by omega
  have hpow := Nat.pow_le_pow_left hl (t+1)
  rw [mul_pow] at hpow
  have hb := (hpow.trans (Nat.mul_le_mul_left _ hdesc)).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hc.trans hcoeff)))
  rw [pow_succ n, mul_comm (n^t) n, ← mul_assoc] at hb
  exact le_of_mul_le_mul_right hb (pow_pos hn t)

/-- Above the coefficient cutoff, distinct rows inject into at most t columns. -/
theorem few_prime_cutoff {a t : ℕ} (s : Finset ℕ) (hcard : t < s.card)
    (hw : ∀ n ∈ s, ∃ k ≥ 1, 2*k ≤ n ∧ n.choose k=a)
    (hp : a.primeFactors.card ≤ t) : a ≤ (2^(t+1)*(t+1).factorial)^t := by
  classical
  choose col hpos hhalf hval using fun n : s => hw n.val n.property
  by_contra! hbig
  have hcol (n : s) : col n ≤ t := by
    by_contra! hh
    have hs : (n.val.choose (col n)).primeFactors.card ≤ t := by rwa [hval n]
    have hb := high_column_bound hh (hhalf n) hs
    have hn : 0 < n.val := by have := hpos n; have := hhalf n; omega
    have h := (coefficient_bound (k:=col n) hn (by have := hhalf n; omega)).trans
      ((Nat.pow_le_pow_right hn hs).trans (Nat.pow_le_pow_left hb t))
    rw [hval n] at h
    omega
  let f (n : s) : Fin t := ⟨col n-1,by have := hcol n; have := hpos n; omega⟩
  have hf : Function.Injective f := by
    intro n m h
    have hv := congrArg Fin.val h
    change col n-1=col m-1 at hv
    have hc : col n=col m := by have := hpos n; have := hpos m; omega
    apply Subtype.ext
    apply row_unique (hpos n) (hhalf n) (hc ▸ hhalf m)
    rw [hval n,hc,hval m]
  exact (Nat.not_le_of_gt hcard) (by simpa using Fintype.card_le_of_injective f hf)

/-- For each threshold this question is a bounded search over integers and columns. -/
def H1 : Prop := ∀ t : ℕ, 5 ≤ t →
  let rows (a : ℕ) := (Icc 1 a).filter fun n =>
    a ∈ (Icc 1 (n/2)).image n.choose
  ∀ a ∈ Icc 1 ((2^(t+1)*(t+1).factorial)^t), t < (rows a).card →
    ∃ b ∈ range a, t ≤ (rows b).card

/-- Beyond the finite range only coefficients with more than t distinct prime divisors remain. -/
def H2 : Prop := ∀ (t a : ℕ) (s : Finset ℕ), 5 ≤ t →
  (2^(t+1)*(t+1).factorial)^t < a → t < a.primeFactors.card → t < s.card →
  (∀ n ∈ s, ∃ k ≥ 1, 2*k ≤ n ∧ n.choose k=a) →
  ∃ (b : ℕ) (u : Finset ℕ), b<a ∧ t ≤ u.card ∧
    ∀ n ∈ u, ∃ k ≥ 1, 2*k ≤ n ∧ n.choose k=b

theorem main : H1 → H2 → OMA.R_Erdos849_erdos_849_R1.H2 := by
  intro hsmall hlarge t a s ht hcard hw
  by_cases ha : a ≤ (2^(t+1)*(t+1).factorial)^t
  · let rows (b : ℕ) := (Icc 1 b).filter fun n =>
      b ∈ (Icc 1 (n/2)).image n.choose
    have hsub : s ⊆ rows a := by
      intro n hn
      obtain ⟨k,hk,hkn,he⟩ := hw n hn
      have hle := column_mono hk hkn
      simp only [Nat.choose_one_right, he] at hle
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hle⟩,?_⟩
      exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk,by omega⟩,he⟩
    have ha0 : 1 ≤ a := by
      obtain ⟨n,hn⟩ := card_pos.mp (by omega : 0 < s.card)
      have := (mem_Icc.mp (mem_filter.mp (hsub hn)).1)
      omega
    obtain ⟨b,hb,hcu⟩ := hsmall t ht a (mem_Icc.mpr ⟨ha0,ha⟩) (hcard.trans_le (card_le_card hsub))
    refine ⟨b,rows b,mem_range.mp hb,hcu,?_⟩
    intro n hn
    obtain ⟨k,hk,he⟩ := mem_image.mp (mem_filter.mp hn).2
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    exact ⟨k,hk1,by omega,he⟩
  · exact hlarge t a s ht (by omega) (by
      by_contra! hp
      exact ha (few_prime_cutoff s hcard hw hp)) hcard hw

end OMA.R_Erdos849_erdos_849_R1_H2_R2

