import OMAReductions.R_Erdos463_erdos_463_R1_H2_R1
import Mathlib

/-!
# A finite Buchstab identity for the rough count in Erdős 463

The discarded integers are grouped by their least prime divisor.
Above the length of the interval each prime contributes at most once.
The unique possible hit is determined by the residue of the left endpoint.
At the given shell scale its cofactor has at most three prime factors
counted with multiplicity, and at most two below the fourth-power boundary.
-/
-- Credit: @ihor-sokoliuk

open Finset
open scoped Classical

namespace OMA.R_Erdos463_erdos_463_R1_H2_R1_H1_R1

/-- Open estimate. The first sum counts only the smaller-prime cofactors.
The second counts prime indices using a single residue and a short factor list. -/
def H1 : Prop :=
  ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ x : ℕ, 16 ^ j ≤ x → x < 16 ^ (j + 1) →
    let L := 2 ^ j
    let small := ∑ p ∈ (Ioc 0 L).filter Nat.Prime,
        ((Ioc (x / p) ((x + L) / p)).filter (fun n => n = 1 ∨ p ≤ n.minFac)).card
    let hits := (((Ioc L (2 * L)).filter Nat.Prime).filter fun p =>
        p - x % p ≤ L ∧
        (∀ q ∈ (x / p + 1).primeFactorsList, p ≤ q) ∧
        (x / p + 1).primeFactorsList.length ≤ (if x + L < p ^ 4 then 2 else 3)).card
    L + 2 * j * hits < 2 * j * (L - small)

/-- A finite least-prime-factor decomposition, including the cofactor one. -/
def H2 : Prop :=
  ∀ x L z : ℕ, 1 ≤ x →
    ((Ioc x (x + L)).filter fun m => z < m.minFac).card +
      (∑ p ∈ (Ioc 0 z).filter Nat.Prime,
        ((Ioc (x / p) ((x + L) / p)).filter (fun n => n = 1 ∨ p ≤ n.minFac)).card) = L

/-- When p exceeds the length there is at most one multiple. The offset
is p when p divides x, since the left endpoint is excluded. -/
theorem residue_interval {x L p : ℕ} (h : L < p) :
    Ioc (x / p) ((x + L) / p) =
      if p - x % p ≤ L then {x / p + 1} else ∅ := by
  have hp : 0 < p := by omega
  have div := Nat.mod_add_div x p
  have rem := Nat.mod_lt x hp
  have low : x / p + 1 ≤ (x + L) / p ↔ p - x % p ≤ L := by
    rw [Nat.le_div_iff_mul_le hp, add_mul, one_mul, mul_comm (x / p)]
    omega
  have high : (x + L) / p < x / p + 2 := by
    rw [Nat.div_lt_iff_lt_mul hp, add_mul, mul_comm (x / p)]
    omega
  split
  · ext i
    rw [mem_Ioc, mem_singleton]
    omega
  · ext i
    simp only [mem_Ioc, notMem_empty, iff_false]
    omega

theorem factor_lower (p : ℕ) (l : List ℕ) (h : ∀ a ∈ l, p ≤ a) :
    p ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem bounded_factors {p y r : ℕ} (hp : 1 < p) (hy : y ≠ 0) (cut : y < p ^ (r+1)) :
    y = 1 ∨ p ≤ y.minFac ↔
    (∀ q ∈ y.primeFactorsList, p ≤ q) ∧ y.primeFactorsList.length ≤ r := by
  rw [Nat.le_minFac]
  constructor
  · intro h
    have all (q : ℕ) (hq : q ∈ y.primeFactorsList) : p ≤ q :=
      h _ (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)
    refine ⟨all, ?_⟩
    by_contra! more
    have le := factor_lower p y.primeFactorsList all
    rw [Nat.prod_primeFactorsList hy] at le
    exact cut.not_ge ((Nat.pow_le_pow_right hp.le (show r + 1 ≤ y.primeFactorsList.length
      from more)).trans le)
  · exact fun h q hq hd => h.1 _ ((Nat.mem_primeFactorsList_iff_dvd hy hq).mpr hd)

/-- The test of the single possible cofactor uses at most three prime
factors, counted with multiplicity, and in the earlier range at most two. -/
theorem big_prime {x L p : ℕ} (hp : p.Prime) (pl : L < p) (hx : x + L < p ^ 5) :
    ((Ioc (x / p) ((x + L) / p)).filter (fun n => n = 1 ∨ p ≤ n.minFac)).card =
    if p - x % p ≤ L ∧
        (∀ q ∈ (x / p + 1).primeFactorsList, p ≤ q) ∧
        (x / p + 1).primeFactorsList.length ≤ (if x + L < p ^ 4 then 2 else 3) then 1 else 0 := by
  rw [residue_interval pl]
  by_cases offset : p - x % p ≤ L
  · have hit : (x / p + 1) * p ≤ x + L := by
      have h := Nat.mod_add_div x p
      rw [add_mul, one_mul, mul_comm (x / p)]
      omega
    have bound : x / p + 1 < p ^ ((if x + L < p ^ 4 then 2 else 3) + 1) := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le p)
      split
      · exact hit.trans_lt (by rw [← pow_succ]; assumption)
      · exact hit.trans_lt (by rw [← pow_succ]; exact hx)
    have hf := bounded_factors hp.one_lt (Nat.succ_ne_zero _) bound
    rw [if_pos offset, filter_singleton]
    by_cases h : x / p + 1 = 1 ∨ p ≤ (x / p + 1).minFac
    · rw [if_pos h, if_pos ⟨offset, hf.mp h⟩, card_singleton]
    · rw [if_neg h, if_neg (fun t => h (hf.mpr t.2)), card_empty]
  · simp [offset]

/-- Transition from the small-prime sum to one residue per larger prime. -/
theorem two_ranges (buchstab : H2) (x L : ℕ) (hx : 1 ≤ x)
    (scale : ∀ p : ℕ, L < p → x + L < p ^ 5) :
    let small := ∑ p ∈ (Ioc 0 L).filter Nat.Prime,
        ((Ioc (x / p) ((x + L) / p)).filter (fun n => n = 1 ∨ p ≤ n.minFac)).card
    let hits := (((Ioc L (2 * L)).filter Nat.Prime).filter fun p =>
        p - x % p ≤ L ∧
        (∀ q ∈ (x / p + 1).primeFactorsList, p ≤ q) ∧
        (x / p + 1).primeFactorsList.length ≤ (if x + L < p ^ 4 then 2 else 3)).card
    small + hits + ((Ioc x (x + L)).filter fun m => 2 * L < m.minFac).card = L := by
  intro small hits
  let A := (Ioc 0 L).filter Nat.Prime
  let B := (Ioc L (2 * L)).filter Nat.Prime
  let f := fun p : ℕ => ((Ioc (x / p) ((x + L) / p)).filter (fun n => n = 1 ∨ p ≤ n.minFac)).card
  have part : (Ioc 0 (2 * L)).filter Nat.Prime = A ∪ B := by
    unfold A B
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (by omega) (by omega)]
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro p ha hb
    exact (mem_Ioc.mp (mem_filter.mp hb).1).1.not_ge (mem_Ioc.mp (mem_filter.mp ha).1).2
  have big : (∑ p ∈ B, f p) = hits := by
    let test := fun p : ℕ => p - x % p ≤ L ∧
        (∀ q ∈ (x / p + 1).primeFactorsList, p ≤ q) ∧
        (x / p + 1).primeFactorsList.length ≤ (if x + L < p ^ 4 then 2 else 3)
    calc
      _ = ∑ p ∈ B, if test p then 1 else 0 := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨h, prime⟩ := mem_filter.mp hp
        have pl := (mem_Ioc.mp h).1
        refine (big_prime prime pl (scale p pl)).trans ?_
        unfold test
        split
        · first | rfl | (split <;> first | rfl | contradiction)
        · first | rfl | (split <;> first | rfl | contradiction)
      _ = hits := by simp [test, hits, B]
  have total := buchstab x L (2 * L) hx
  rw [part, sum_union dis] at total
  change _ + ((∑ p ∈ A, f p) + ∑ p ∈ B, f p) = L at total
  rw [big] at total
  rw [add_comm]
  exact total

theorem shell_scale {j x : ℕ} (hj : 4 ≤ j) (hi : x < 16 ^ (j + 1)) :
    ∀ p : ℕ, 2 ^ j < p → x + 2 ^ j < p ^ 5 := by
  intro p hp
  let L := 2 ^ j
  have hL : 16 ≤ L := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have xlt : x < L ^ 4 * 16 := by
    change x < (2 ^ j) ^ 4 * 16
    rw [← pow_mul, mul_comm j 4, pow_mul]
    rwa [pow_succ] at hi
  have h : 17 ≤ p := by change L < p at hp; omega
  calc
    _ < L ^ 4 * 16 + L := Nat.add_lt_add_right xlt _
    _ ≤ L ^ 4 * 16 + L ^ 4 := add_le_add le_rfl (le_self_pow₀ (by omega) (by decide))
    _ = L ^ 4 * 17 := by ring
    _ ≤ p ^ 4 * p := Nat.mul_le_mul (Nat.pow_le_pow_left hp.le _) h
    _ = p ^ 5 := (pow_succ p 4).symm

theorem shell_iff (buchstab : H2) (j x : ℕ) (hj : 4 ≤ j)
    (lo : 16 ^ j ≤ x) (hi : x < 16 ^ (j + 1)) :
    let L := 2 ^ j
    let small := ∑ p ∈ (Ioc 0 L).filter Nat.Prime,
        ((Ioc (x / p) ((x + L) / p)).filter (fun n => n = 1 ∨ p ≤ n.minFac)).card
    let hits := (((Ioc L (2 * L)).filter Nat.Prime).filter fun p =>
        p - x % p ≤ L ∧
        (∀ q ∈ (x / p + 1).primeFactorsList, p ≤ q) ∧
        (x / p + 1).primeFactorsList.length ≤ (if x + L < p ^ 4 then 2 else 3)).card
    L < 2 * j * ((Ioc x (x + L)).filter fun m => 2 * L < m.minFac).card ↔
      L + 2 * j * hits < 2 * j * (L - small) := by
  intro L small hits
  let rough := ((Ioc x (x + L)).filter fun m => 2 * L < m.minFac).card
  have eq : small + hits + rough = L :=
    two_ranges buchstab x L ((Nat.one_le_pow _ _ (by decide)).trans lo) (shell_scale hj hi)
  have h : L - small = rough + hits := by omega
  rw [h, mul_add, add_lt_add_iff_right]

theorem converse (buchstab : H2) (h : OMA.R_Erdos463_erdos_463_R1_H2_R1.H1) : H1 := by
  obtain ⟨J, hJ⟩ := h
  refine ⟨max 4 J, ?_⟩
  intro j hj x lo hi
  exact (shell_iff buchstab j x (by omega) lo hi).mp (hJ j (by omega) x lo hi)

theorem main : H1 → H2 → OMA.R_Erdos463_erdos_463_R1_H2_R1.H1 := by
  rintro ⟨J, hJ⟩ buchstab
  refine ⟨max 4 J, ?_⟩
  intro j hj x lo hi
  exact (shell_iff buchstab j x (by omega) lo hi).mpr (hJ j (by omega) x lo hi)

end OMA.R_Erdos463_erdos_463_R1_H2_R1_H1_R1

