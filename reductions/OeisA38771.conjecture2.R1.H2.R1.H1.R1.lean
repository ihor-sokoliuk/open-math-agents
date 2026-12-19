import OMAReductions.R_OeisA38771_conjecture2_R1_H2_R1
import Mathlib

-- Reduction OeisA38771.conjecture2.R1.H2.R1.H1.R1
-- Credit: @ihor-sokoliuk
-- Parent: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA38771.conjecture2.R1.H2.R1.lean

/-!
Two analytic inputs suffice for the prime count. The first bounds the
logarithm of the primorial. The second concerns the increment of the
Chebyshev psi function between two integers. The endpoints are shifted
by one because the original interval is closed on the left only.

The proper prime powers in the increment are controlled here, without a
density hypothesis. Bertrand's theorem on six consecutive steps puts the
primorial above p^6. In a window of length less than p^3 this allows at
most one power for each exponent greater than one.
-/

namespace OMA.R_OeisA38771_conjecture2_R1_H2_R1_H1_R1

open Finset ArithmeticFunction

/-- A global upper bound for the logarithm of the primorial. -/
def H1 : Prop := ∀ n : ℕ, 133 < n →
  let p := Nat.nth Nat.Prime n
  let Q := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i
  4 * Real.log (Q : ℝ) ≤ 5 * (p : ℝ)

/-- A lower bound for the local Chebyshev increment, including proper powers. -/
def H2 : Prop := ∀ n : ℕ, 133 < n →
  let p := Nat.nth Nat.Prime n
  let Q := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i
  24 * ((p : ℝ)^3 - (p : ℝ)^2) ≤
    25 * (Chebyshev.psi ((Q+p^3-1 : ℕ) : ℝ) - Chebyshev.psi ((Q+p^2-1 : ℕ) : ℝ))

private lemma bertrand_iter (m j : ℕ) :
    Nat.nth Nat.Prime (m+j) ≤ 2^j * Nat.nth Nat.Prime m := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨q,hq,hlt,hle⟩ := Nat.exists_prime_lt_and_le_two_mul _
      (Nat.prime_nth_prime (m+j)).ne_zero
    obtain ⟨i,rfl⟩ := Nat.subset_range_nth (p := Nat.Prime) hq
    have hi := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hlt
    calc
      _ ≤ Nat.nth Nat.Prime i :=
        (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (by omega)
      _ ≤ _ := hle
      _ ≤ 2 * (2^j * Nat.nth Nat.Prime m) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

lemma primorial_six (n : ℕ) (hn : 42 ≤ n) :
    (Nat.nth Nat.Prime n)^6 ≤ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 6 ≤ n by omega)
  have hl : 2^36 ≤ ∏ i ∈ Finset.range m, Nat.nth Nat.Prime i := by
    calc
      _ ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
      _ = ∏ _i ∈ Finset.range m, (2:ℕ) := by simp
      _ ≤ _ := Finset.prod_le_prod' fun i _ => (Nat.prime_nth_prime i).two_le
  have hr : (Nat.nth Nat.Prime m)^6 ≤
      ∏ i ∈ Finset.range 6, Nat.nth Nat.Prime (m+i) := by
    rw [show (Nat.nth Nat.Prime m)^6 =
      ∏ _i ∈ Finset.range 6, Nat.nth Nat.Prime m by simp]
    exact Finset.prod_le_prod' fun i _ =>
      (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  rw [Finset.prod_range_add]
  calc
    _ ≤ (2^6 * Nat.nth Nat.Prime m)^6 := Nat.pow_le_pow_left (bertrand_iter m 6) 6
    _ = 2^36 * (Nat.nth Nat.Prime m)^6 := by rw [mul_pow, ← pow_mul]
    _ ≤ _ := Nat.mul_le_mul hl hr

/-- The gap after a k-th power above p^6 is at least p^3 when k ≥ 2. -/
lemma power_gap {p a b k : ℕ} (ha : 0 < a) (hk : 2 ≤ k)
    (hlo : p^6 ≤ a^k) (hlt : a^k < b^k) :
    a^k + p^3 ≤ b^k := by
  have hab : a < b := lt_of_not_ge fun h => hlt.not_ge (Nat.pow_le_pow_left h k)
  have hbig : p^3 ≤ a^(k-1) := by
    by_contra! h
    have hh := Nat.pow_lt_pow_left h (show 2 ≠ 0 by decide)
    rw [← pow_mul, ← pow_mul] at hh
    exact hh.not_ge (hlo.trans (Nat.pow_le_pow_right ha (by omega)))
  have heq : a^(k-1)*a = a^k := by
    rw [← pow_succ, show k-1+1=k by omega]
  calc
    _ ≤ a^k + a^(k-1) := Nat.add_le_add_left hbig _
    _ = a^(k-1)*(a+1) := by rw [mul_add, mul_one, heq]
    _ ≤ b^(k-1)*b := Nat.mul_le_mul (Nat.pow_le_pow_left hab.le _) hab
    _ = b^k := by rw [← pow_succ, show k-1+1=k by omega]

private lemma prime_power_rep {x : ℕ} (h : IsPrimePow x) (hn : ¬ x.Prime) :
    ∃ k b : ℕ, 2 ≤ k ∧ b.Prime ∧ b^k = x := by
  obtain ⟨b,k,hb,hk,rfl⟩ := (isPrimePow_nat_iff x).mp h
  refine ⟨k,b,?_,hb,rfl⟩
  by_contra! hlt
  exact hn (by simpa [show k=1 by omega] using hb)

lemma sparse_powers {Q p : ℕ} (hQ : p^6 ≤ Q) (hu : Q+p^3 ≤ 2^(2*p)) :
    ((Finset.Ico (p^2) (p^3)).filter
      (fun c => IsPrimePow (Q+c) ∧ ¬ (Q+c).Prime)).card ≤ 2*p := by
  let S := (Finset.Ico (p^2) (p^3)).filter
    (fun c => IsPrimePow (Q+c) ∧ ¬ (Q+c).Prime)
  have rep (c : ℕ) (hc : c ∈ S) : ∃ k b : ℕ, 2 ≤ k ∧ b.Prime ∧ b^k = Q+c :=
    prime_power_rep (Finset.mem_filter.mp hc).2.1 (Finset.mem_filter.mp hc).2.2
  choose! f g hf hg hpow using rep
  have hu' (c : ℕ) (hc : c ∈ S) : c < p^3 :=
    (Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1).2
  have uniq (c d : ℕ) (hc : c ∈ S) (hd : d ∈ S) (he : f c = f d) : d ≤ c := by
    by_contra! hlt
    have h1 := hpow c hc
    have h2 := hpow d hd
    rw [← he] at h2
    have hgap := power_gap (p:=p) (a:=g c) (b:=g d) (hg c hc).pos (hf c hc)
      (by omega) (by omega)
    have := hu' d hd
    omega
  rw [← Finset.card_range (2*p)]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro c hc
    apply Finset.mem_range.mpr
    by_contra! hgt
    have hpow' := (Nat.pow_le_pow_right (show 0 < 2 by decide) hgt).trans
      (Nat.pow_le_pow_left (hg c hc).two_le (f c))
    rw [hpow c hc] at hpow'
    have := hu' c hc
    omega
  · exact fun c hc d hd h => Nat.le_antisymm (uniq d c hd hc h.symm) (uniq c d hc hd h)
/-- The two integer endpoints for the closed-open interval of translates. -/
lemma psi_window {Q p : ℕ} (hQ : 0 < Q) (hp : 0 < p) :
    Chebyshev.psi ((Q+p^3-1 : ℕ) : ℝ) - Chebyshev.psi ((Q+p^2-1 : ℕ) : ℝ) =
      ∑ c ∈ Finset.Ico (p^2) (p^3), vonMangoldt (Q+c) := by
  have hle : p^2 ≤ p^3 := Nat.pow_le_pow_right hp (by decide)
  have hr (m : ℕ) : Chebyshev.psi ((Q+m-1 : ℕ) : ℝ) =
      ∑ i ∈ Finset.range (m+Q), vonMangoldt i := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    have hset : Finset.Icc 0 (Q+m-1) = Finset.range (m+Q) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_range]
      omega
    rw [hset]
  rw [hr, hr, Finset.sum_Ico_add vonMangoldt]
  exact (Finset.sum_Ico_eq_sub (f:=fun i : ℕ => vonMangoldt i)
    (show p^2+Q ≤ p^3+Q by omega)).symm

private lemma proper_weight {x : ℕ} (h : IsPrimePow x) (hn : ¬ x.Prime) :
    2 * vonMangoldt x ≤ Real.log (x:ℝ) := by
  obtain ⟨k,b,hk,hb,rfl⟩ := prime_power_rep h hn
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime hb, Nat.cast_pow, Real.log_pow]
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast hb.one_lt.le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (Real.log_nonneg hb')

lemma weight_bound {Q p : ℕ} (hp : 0 < p) (hQ : p^6 ≤ Q)
    (hu : Q+p^3 ≤ 2^(2*p)) :
    (∑ c ∈ Finset.Ico (p^2) (p^3), vonMangoldt (Q+c)) ≤
    ((((Finset.Ico (p^2) (p^3)).filter (fun c => (Q+c).Prime)).card : ℝ) + p) *
      Real.log ((Q+p^3 : ℕ) : ℝ) := by
  let I := Finset.Ico (p^2) (p^3)
  let S := I.filter (fun c => (Q+c).Prime)
  let T := I.filter (fun c => IsPrimePow (Q+c) ∧ ¬ (Q+c).Prime)
  let L := Real.log ((Q+p^3 : ℕ) : ℝ)
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q+p^3 by omega))
  have hlog (c : ℕ) (hc : c ∈ I) : Real.log ((Q+c : ℕ) : ℝ) ≤ L := by
    have hh := (Finset.mem_Ico.mp hc).2
    exact Real.log_le_log (by positivity) (by exact_mod_cast (show Q+c ≤ Q+p^3 by omega))
  have hpt (c : ℕ) (hc : c ∈ I) :
      vonMangoldt (Q+c) ≤ (if (Q+c).Prime then L else 0) +
        (if IsPrimePow (Q+c) ∧ ¬ (Q+c).Prime then L/2 else 0) := by
    by_cases h : (Q+c).Prime
    · simpa [h, ArithmeticFunction.vonMangoldt_apply_prime h] using hlog c hc
    by_cases h' : IsPrimePow (Q+c)
    · simp only [h, h', not_false_eq_true, and_self, if_true, if_false, zero_add]
      linarith [proper_weight h' h, hlog c hc]
    · simp [h, h', ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h']
  have ht : (T.card : ℝ) ≤ 2 * (p:ℝ) := by exact_mod_cast sparse_powers hQ hu
  calc
    _ ≤ ∑ c ∈ I, ((if (Q+c).Prime then L else 0) +
          (if IsPrimePow (Q+c) ∧ ¬ (Q+c).Prime then L/2 else 0)) :=
      Finset.sum_le_sum hpt
    _ = (S.card : ℝ) * L + (T.card : ℝ) * (L/2) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp [S, T]
    _ ≤ ((S.card : ℝ) + p) * L := by nlinarith [mul_le_mul_of_nonneg_right ht hL]

private lemma endpoint {Q p : ℕ} (hp : 136 ≤ p) (hQ : p^6 ≤ Q)
    (hl : 4 * Real.log (Q : ℝ) ≤ 5 * (p : ℝ)) :
    Real.log ((Q+p^3 : ℕ) : ℝ) ≤ 5/4 * (p:ℝ) + 1 ∧ Q+p^3 ≤ 2^(2*p) := by
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hsmall : p^3 ≤ Q := (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 6)).trans hQ
  have hle : Real.log ((Q+p^3 : ℕ) : ℝ) ≤ 5/4 * (p:ℝ) + 1 := by
    have hu := Real.log_le_log (by positivity : 0 < ((Q+p^3 : ℕ) : ℝ))
      (show ((Q+p^3 : ℕ) : ℝ) ≤ 2 * (Q:ℝ) by exact_mod_cast (show Q+p^3 ≤ 2*Q by omega))
    rw [Real.log_mul (by norm_num) (by positivity)] at hu
    linarith [Real.log_two_lt_d9]
  refine ⟨hle, ?_⟩
  by_contra! h
  have hu := Real.log_le_log (by positivity : 0 < ((2^(2*p) : ℕ) : ℝ))
    (Nat.cast_le.mpr h.le)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hu
  push_cast at hu hle
  have hp' : 136 ≤ (p:ℝ) := by exact_mod_cast hp
  nlinarith [Real.log_two_gt_d9]

private lemma margin {p c : ℝ} (hp : 136 ≤ p) (hc : 4*c ≤ 3*p^2) :
    25 * ((c+p)*(5/4*p+1)) < 24 * (p^3-p^2) := by
  have h1 := mul_le_mul_of_nonneg_right hc (show 0 ≤ 5/4*p+1 by linarith)
  have h2 : 136*p^2 ≤ p^3 := by nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg p)]
  have h3 : 136*p ≤ p^2 := by nlinarith
  linarith

theorem main : H1 → H2 → OMA.R_OeisA38771_conjecture2_R1_H2_R1.H1 := by
  intro h1 h2 n hn
  let p := Nat.nth Nat.Prime n
  let Q := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i
  let c := ((Finset.Ico (p^2) (p^3)).filter (fun a => (Q+a).Prime)).card
  have hp : 136 ≤ p := (show 136 ≤ n+2 by omega).trans (Nat.add_two_le_nth_prime n)
  have hQ : p^6 ≤ Q := primorial_six n (by omega)
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  obtain ⟨hlog,hu⟩ := endpoint hp hQ (h1 n hn)
  have lower : 24 * ((p : ℝ)^3 - (p : ℝ)^2) ≤
      25 * (Chebyshev.psi ((Q+p^3-1 : ℕ) : ℝ) - Chebyshev.psi ((Q+p^2-1 : ℕ) : ℝ)) :=
    h2 n hn
  rw [psi_window hQ0 (by omega : 0 < p)] at lower
  have bound := (weight_bound (by omega : 0 < p) hQ hu).trans
    (mul_le_mul_of_nonneg_left hlog (show 0 ≤ (c:ℝ)+p by positivity))
  change 3*p^2 < 4*c
  by_contra! hc
  have hmargin := margin (p:=(p:ℝ)) (c:=(c:ℝ)) (by exact_mod_cast hp) (by exact_mod_cast hc)
  exact hmargin.not_ge (lower.trans (mul_le_mul_of_nonneg_left bound (by norm_num)))

end OMA.R_OeisA38771_conjecture2_R1_H2_R1_H1_R1
