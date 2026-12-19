import OMAReductions.R_Erdos233_erdos_233_R2
import Mathlib

-- Reduction Erdos233.erdos_233.R2.H2.R1
-- Credit: @ihor-sokoliuk
-- Parent: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos233.erdos_233.R2.lean

/-!
A large prime gap contains a full prime-free cell of a fixed dyadic grid.
At each scale different gaps give different cells. Only cell lengths
exceeding the binary logarithm of the ambient endpoint need be counted.
The grid is in the integers themselves, independent of the prime indices.
-/

namespace OMA.R_Erdos233_erdos_233_R2_H2_R1

open Finset

/-- An elementary endpoint estimate for the zero-based nth prime. -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → Nat.nth Nat.Prime N ≤ 16 * N * Nat.log 2 N

/-- The total squared length of prime-free aligned cells longer than m
inside [0,2^m), summed over all dyadic scales. -/
def H2 : Prop :=
  ∃ B m₀ : ℕ, ∀ m ≥ m₀,
    (∑ j ∈ (Finset.range (m+1)).filter (fun j => m < 2^j),
      4^j * ((Finset.range (2^(m-j))).filter (fun k =>
        ((Finset.Ico (k*2^j) ((k+1)*2^j)).filter Nat.Prime) = ∅)).card) ≤ B * 2^m * m

private lemma monotone_nth {a b : ℕ} (h : a ≤ b) :
    Nat.nth Nat.Prime a ≤ Nat.nth Nat.Prime b :=
  (Nat.nth_le_nth (p:=Nat.Prime) Nat.infinite_setOfPred_prime).mpr h

private lemma not_between {q n : ℕ} (hlo : Nat.nth Nat.Prime n < q)
    (hhi : q < Nat.nth Nat.Prime (n+1)) : ¬ Nat.Prime q := by
  intro hq
  obtain ⟨i,rfl⟩ := Nat.subset_range_nth (p:=Nat.Prime) hq
  have h1 := (Nat.nth_lt_nth (p:=Nat.Prime) Nat.infinite_setOfPred_prime).mp hlo
  have h2 := (Nat.nth_lt_nth (p:=Nat.Prime) Nat.infinite_setOfPred_prime).mp hhi
  omega

/-- The first aligned cell starting strictly after the left prime is empty
as soon as the gap is at least twice the cell length. -/
lemma aligned_empty (n L : ℕ) (hl : 0 < L) (h : 2*L ≤ primeGap n) :
    let k := Nat.nth Nat.Prime n / L + 1
    Nat.nth Nat.Prime n < k*L ∧ (k+1)*L ≤ Nat.nth Nat.Prime (n+1) ∧
      ∀ q ∈ Finset.Ico (k*L) ((k+1)*L), ¬ Nat.Prime q := by
  let a := Nat.nth Nat.Prime n
  let k := a/L + 1
  have h1 : a < k*L := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self _)
  have h2 : (k+1)*L ≤ Nat.nth Nat.Prime (n+1) := by
    have ha := Nat.div_mul_le_self a L
    change 2*L ≤ Nat.nth Nat.Prime (n+1)-a at h
    unfold k
    rw [add_mul, add_mul, one_mul]
    omega
  refine ⟨h1,h2,?_⟩
  intro q hq
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hq
  exact not_between (h1.trans_le hlo) (hhi.trans_le h2)

lemma empty_scale (N m j : ℕ) (hj : j ≤ m) (hN : Nat.nth Nat.Prime N ≤ 2^m) :
    ((Finset.range N).filter (fun n => 2*2^j ≤ primeGap n)).card ≤
      ((Finset.range (2^(m-j))).filter (fun k =>
        ((Finset.Ico (k*2^j) ((k+1)*2^j)).filter Nat.Prime) = ∅)).card := by
  let L := 2^j
  let S := (Finset.range N).filter (fun n => 2*L ≤ primeGap n)
  let f := fun n => Nat.nth Nat.Prime n / L + 1
  have hL : 0 < L := by unfold L; positivity
  have cell (n : ℕ) (hn : n ∈ S) := aligned_empty n L hL (Finset.mem_filter.mp hn).2
  have strict (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) : f a ≠ f b := by
    have hu : (f a + 1)*L ≤ Nat.nth Nat.Prime b :=
      (cell a ha).2.1.trans (monotone_nth hab)
    have hl : Nat.nth Nat.Prime b < f b*L := (cell b hb).1
    intro he
    rw [he, add_mul, one_mul] at hu
    omega
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro a ha
    have haN := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have h0 : ((Finset.Ico (f a * L) ((f a+1)*L)).filter Nat.Prime) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro q hq
      exact (cell a ha).2.2 q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h0⟩
    have hu : (f a + 1)*L ≤ 2^m :=
      (cell a ha).2.1.trans ((monotone_nth haN).trans hN)
    have hid : 2^(m-j)*L = 2^m := by unfold L; rw [← pow_add, Nat.sub_add_cancel hj]
    exact Nat.le_of_mul_le_mul_right (hu.trans hid.ge) hL
  · intro a ha b hb he
    exact le_antisymm (le_of_not_gt fun h => strict b a hb ha h he.symm)
      (le_of_not_gt fun h => strict a b ha hb h he)

lemma charge_gap {m d : ℕ} (hm : 0 < m) (hd : d ≤ 2^m) :
    d^2 ≤ 16*m^2 + 16 * ∑ j ∈ (Finset.range (m+1)).filter (fun j => m < 2^j),
      if 2*2^j ≤ d then (4:ℕ)^j else 0 := by
  by_cases h : d ≤ 4*m
  · exact (show d^2 ≤ 16*m^2 by nlinarith).trans (Nat.le_add_right _ _)
  have hd' : d ≠ 0 := by omega
  have hlog : 1 ≤ Nat.log 2 d :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) hd').mpr (by omega)
  let j := Nat.log 2 d - 1
  have he : Nat.log 2 d = j+1 := by unfold j; omega
  have hlo := Nat.pow_log_le_self 2 hd'
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  rw [he, pow_succ] at hlo
  rw [he, pow_succ, pow_succ] at hhi
  have hj : j ≤ m := by
    by_contra! hj
    have := Nat.pow_lt_pow_right (show 1 < 2 by decide) hj
    omega
  have hmem : j ∈ (Finset.range (m+1)).filter (fun j => m < 2^j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  have hterm := Finset.single_le_sum
    (f := fun i => if 2*2^i ≤ d then (4:ℕ)^i else 0) (fun _ _ => Nat.zero_le _) hmem
  rw [if_pos (by omega : 2*2^j ≤ d)] at hterm
  have hsq : d^2 ≤ 16*4^j := by
    calc
      _ ≤ (4*2^j)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 16*4^j := by rw [mul_pow, ← pow_mul, mul_comm j, pow_mul]; rfl
  exact (hsq.trans (Nat.mul_le_mul_left 16 hterm)).trans (Nat.le_add_left _ _)
/-- The finite comparison requires no estimate on the distribution of primes. -/
lemma grid_bound (N m : ℕ) (hm : 0 < m) (hN : Nat.nth Nat.Prime N ≤ 2^m) :
    ∑ n ∈ Finset.range N, (primeGap n)^2 ≤ 16*N*m^2 +
      16 * ∑ j ∈ (Finset.range (m+1)).filter (fun j => m < 2^j),
        4^j * ((Finset.range (2^(m-j))).filter (fun k =>
          ((Finset.Ico (k*2^j) ((k+1)*2^j)).filter Nat.Prime) = ∅)).card := by
  let J := (Finset.range (m+1)).filter (fun j => m < 2^j)
  let w := fun n j => if 2*2^j ≤ primeGap n then (4:ℕ)^j else 0
  have hs (n : ℕ) (hn : n ∈ Finset.range N) :
      (primeGap n)^2 ≤ 16*m^2 + 16 * ∑ j ∈ J, w n j := by
    apply charge_gap hm
    exact (Nat.sub_le _ _).trans ((monotone_nth (Finset.mem_range.mp hn)).trans hN)
  calc
    _ ≤ ∑ n ∈ Finset.range N, (16*m^2 + 16 * ∑ j ∈ J, w n j) :=
      Finset.sum_le_sum hs
    _ = 16*N*m^2 + 16 * ∑ j ∈ J, ∑ n ∈ Finset.range N, w n j := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← Finset.mul_sum, Finset.sum_comm]
      ring
    _ ≤ _ := by
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_left
      apply Finset.sum_le_sum
      intro j hj
      have hjm : j ≤ m := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        omega
      have h := empty_scale N m j hjm hN
      unfold w
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ h

private lemma size {N : ℕ} (hN : 2 ≤ N) :
    let L := Nat.log 2 N
    let m := L + Nat.log 2 L + 6
    0 < L ∧ L ≤ m ∧ m ≤ 8*L ∧ 16*N*L ≤ 2^m ∧ 2^m ≤ 64*N*L := by
  let L := Nat.log 2 N
  have hL : 0 < L :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : N ≠ 0)).mpr (by omega)
  have hlo := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hlu := Nat.pow_log_le_self 2 (by omega : L ≠ 0)
  have h1 : N ≤ 2^L * 2 := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    rw [pow_succ] at this
    exact this.le
  have h2 : L ≤ 2^(Nat.log 2 L) * 2 := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
    rw [pow_succ] at this
    exact this.le
  have h3 := Nat.log_le_self 2 (Nat.log 2 N)
  refine ⟨hL, by omega, by omega, ?_, ?_⟩
  · rw [pow_add, pow_add]
    calc
      _ ≤ 16*(2^L*2)*(2^(Nat.log 2 L)*2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 16 h1) h2
      _ = _ := by unfold L; ring
  · rw [pow_add, pow_add]
    calc
      _ ≤ N*L*2^6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hlo hlu)
      _ = _ := by unfold L; ring

theorem main : H1 → H2 → OMA.R_Erdos233_erdos_233_R2.H2 := by
  rintro h1 ⟨B,m₀,h2⟩
  refine ⟨1024+8192*B, max 2 (2^m₀), ?_⟩
  intro N hN
  obtain ⟨hn,hpow⟩ := max_le_iff.mp hN
  let L := Nat.log 2 N
  let m := L + Nat.log 2 L + 6
  obtain ⟨hL,hlm,hm,hl,hu⟩ := size hn
  have hm₀ : m₀ ≤ L := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : N ≠ 0)).mpr hpow
  have hmn : 0 < m := hL.trans_le hlm
  have hbound := grid_bound N m hmn ((h1 N hn).trans hl)
  calc
    _ ≤ 16*N*m^2 + 16 * (B*2^m*m) :=
      hbound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16 (h2 m (hm₀.trans hlm))) _)
    _ ≤ 16*N*(8*L)^2 + 16*(B*(64*N*L)*(8*L)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hm))
    _ = _ := by unfold L; ring

end OMA.R_Erdos233_erdos_233_R2_H2_R1
