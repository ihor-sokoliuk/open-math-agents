import OMAReductions.R_oeis_a301925_R1_H2_R1
import Mathlib

/-!
# Shifted correlations and a one-sided progression estimate

The variable x denotes the right endpoint. Restricting it to (4n,X]
keeps both arguments of the von Mangoldt function in [1,X]. The two
analytic inputs concern unrestricted pair mass and its distribution
across admissible classes. The third input controls the total weight
lost to proper prime powers, uniformly in the shift and modulus.
-/

namespace OMA.R_oeis_a301925_R1_H2_R1_H1_R1

open Finset ArithmeticFunction

/-- Positive linear mass along an unbounded sequence of cutoffs. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ X ≥ N,
    c * X ≤ ∑ x ∈ Ioc (4*n) X, Λ (x-4*n) * Λ x

/-- One-sided discrepancy from the average over all residue classes.
Only the lower estimate for admissible classes is required. -/
def H2 : Prop :=
  ∀ n M a : ℕ, 0 < n → 0 < M → Squarefree M → M.Coprime a → M.Coprime (a+4*n) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N,
      (∑ x ∈ Ioc (4*n) X, Λ (x-4*n) * Λ x) ≤
      M * (∑ x ∈ (Ioc (4*n) X).filter (fun x => a ≡ x-4*n [MOD M]), Λ (x-4*n) * Λ x) + ε * X

/-- The sum of the non-prime weights remains sublinear after multiplication
by the universal bound for the other endpoint and a factor two. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N,
    2 * Real.log X * (∑ x ∈ (Ioc 0 X).filter (fun x : ℕ => ¬ x.Prime), Λ x) ≤ ε * X

theorem mangoldt_bound {x X : ℕ} (hp : 0 < x) (hx : x ≤ X) :
    Λ x ≤ Real.log X :=
  vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hx))

/-- A single endpoint can charge each non-prime value at most once. -/
theorem one_side (S : Finset ℕ) (f g : ℕ → ℕ) {X : ℕ} (hX : 0 < X)
    (hi : Set.InjOn f S) (hf : ∀ x ∈ S, f x ∈ Ioc 0 X)
    (hg : ∀ x ∈ S, g x ∈ Ioc 0 X) :
    (∑ x ∈ S.filter (fun x => ¬(f x).Prime), Λ (f x) * Λ (g x)) ≤
      Real.log X * ∑ y ∈ (Ioc 0 X).filter (fun y : ℕ => ¬ y.Prime), Λ y := by
  let T := S.filter (fun x => ¬ (f x).Prime)
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have hsub : T.image f ⊆ (Ioc 0 X).filter (fun y => ¬ y.Prime) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hf x hx,hn⟩
  calc
    _ ≤ Real.log X * ∑ x ∈ T, Λ (f x) := by
      rw [mul_sum]
      apply sum_le_sum
      intro x hx
      obtain ⟨h1,h2⟩ := mem_Ioc.mp (hg x (mem_filter.mp hx).1)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (mangoldt_bound h1 h2) vonMangoldt_nonneg
    _ = Real.log X * ∑ y ∈ T.image f, Λ y := by
      rw [sum_image (hi.mono (show (T : Set ℕ) ⊆ S from fun _ h => (mem_filter.mp h).1))]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)) hlog

/-- A finite estimate with both exceptional sets included. Composite
endpoints of zero weight do not affect the bound. -/
theorem pair_bound {d X : ℕ} (hX : 0 < X) (S : Finset ℕ) (hs : S ⊆ Ioc d X) :
    (∑ x ∈ S, Λ (x-d) * Λ x) ≤
      (∑ x ∈ S.filter (fun x => (x-d).Prime ∧ x.Prime), Λ (x-d) * Λ x) +
      2 * Real.log X * (∑ y ∈ (Ioc 0 X).filter (fun y : ℕ => ¬ y.Prime), Λ y) := by
  have hl (x) (hx : x ∈ S) : x-d ∈ Ioc 0 X := by
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (hs hx)
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have hr (x) (hx : x ∈ S) : x ∈ Ioc 0 X := by
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (hs hx)
    exact mem_Ioc.mpr ⟨by omega,h2⟩
  have hi : Set.InjOn (fun x => x-d) S := by
    intro x hx y hy he
    have h1 := (mem_Ioc.mp (hs hx)).1
    have h2 := (mem_Ioc.mp (hs hy)).1
    dsimp only at he
    omega
  have h1 := one_side S (fun x => x-d) (fun x => x) hX hi hl hr
  have h2 := one_side S (fun x => x) (fun x => x-d) hX (fun _ _ _ _ h => h) hr hl
  have hsplit : (∑ x ∈ S, Λ (x-d) * Λ x) ≤
      (∑ x ∈ S.filter (fun x => (x-d).Prime ∧ x.Prime), Λ (x-d) * Λ x) +
      ((∑ x ∈ S.filter (fun x => ¬(x-d).Prime), Λ (x-d) * Λ x) +
      (∑ x ∈ S.filter (fun x => ¬x.Prime), Λ x * Λ (x-d))) := by
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have hp : 0 ≤ Λ (x-d) * Λ x := mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
    rw [mul_comm (Λ x) (Λ (x-d))]
    split_ifs <;> first | linarith | tauto
  linarith only [h1,h2,hsplit]

theorem count_bound {d X : ℕ} (hX : 0 < X) (S : Finset ℕ) (hs : S ⊆ Ioc d X) :
    (∑ x ∈ S, Λ (x-d) * Λ x) ≤
      ((S.filter fun x => (x-d).Prime ∧ x.Prime).card : ℝ) * (Real.log X)^2 +
      2 * Real.log X * (∑ y ∈ (Ioc 0 X).filter (fun y : ℕ => ¬ y.Prime), Λ y) := by
  apply (pair_bound hX S hs).trans
  apply add_le_add_left
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  obtain ⟨hl,hr⟩ := mem_Ioc.mp (hs (mem_filter.mp hx).1)
  rw [sq]
  exact mul_le_mul (mangoldt_bound (by omega) (by omega)) (mangoldt_bound (by omega) hr)
    vonMangoldt_nonneg (Real.log_nonneg (by exact_mod_cast hX))

/-- The weighted mass on actual prime pairs in the specified class
retains a fixed positive fraction of the global linear lower bound. -/
theorem prime_mass (h1 : H1) (h2 : H2) (h3 : H3) (n M a : ℕ)
    (hn : 0 < n) (hm : 0 < M) (hs : Squarefree M)
    (ha : M.Coprime a) (hb : M.Coprime (a+4*n)) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ X ≥ N,
      c * X ≤ ∑ x ∈ ((Ioc (4*n) X).filter (fun x => a ≡ x-4*n [MOD M])).filter
        (fun x => (x-4*n).Prime ∧ x.Prime), Λ (x-4*n) * Λ x := by
  obtain ⟨c,hc,hcX⟩ := h1 n hn
  have hm' : (0 : ℝ) < M := by positivity
  obtain ⟨A,hA⟩ := h2 n M a hn hm hs ha hb (c/4) (by positivity)
  obtain ⟨B,hB⟩ := h3 (c/4/M) (by positivity)
  refine ⟨c/2/M,by positivity,?_⟩
  intro N
  obtain ⟨X,hX,hl⟩ := hcX (A+B+N+1)
  refine ⟨X,by omega,?_⟩
  have hu := hA X (by omega)
  let S := (Ioc (4*n) X).filter (fun x => a ≡ x-4*n [MOD M])
  have hp := pair_bound (by omega : 0 < X) S (filter_subset _ _)
  have he := mul_le_mul_of_nonneg_left (hB X (by omega)) hm'.le
  rw [← mul_assoc (M : ℝ) (c/4/M) (X : ℝ), mul_div_cancel₀ _ hm'.ne'] at he
  have hmup := mul_le_mul_of_nonneg_left hp hm'.le
  apply le_of_mul_le_mul_left _ hm'
  rw [← mul_assoc, mul_div_cancel₀ _ hm'.ne']
  unfold S at hmup
  linarith only [hl,hu,he,hmup]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a301925_R1_H2_R1.H1 := by
  intro h1 h2 h3 n M a hn hm hs ha hb B
  obtain ⟨c,hc,hX⟩ := prime_mass h1 h2 h3 n M a hn hm hs ha hb
  let Y := a+M*B+4*n
  let C := ∑ x ∈ Ioc (4*n) Y, Λ (x-4*n) * Λ x
  obtain ⟨N,hN⟩ := exists_nat_gt (C/c)
  obtain ⟨X,hNX,hX⟩ := hX N
  have hlt : C < c*X := by
    rw [mul_comm, ← div_lt_iff₀ hc]
    exact lt_of_lt_of_le hN (by exact_mod_cast hNX)
  by_contra hnone
  apply hlt.not_ge
  refine hX.trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro x hx
    obtain ⟨hx,hp,hq⟩ := mem_filter.mp hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    refine mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1,?_⟩
    by_contra! hlarge
    unfold Y at hlarge
    obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (by omega : a ≤ x-4*n)).mp he
    have hbt : B ≤ t := by
      by_contra! ht'
      have := Nat.mul_le_mul_left M ht'.le
      omega
    have hx' : a+M*t = x-4*n := by omega
    exact hnone ⟨t,hbt,hx'.symm ▸ hp,(show a+M*t+4*n = x by omega).symm ▸ hq⟩
  · exact fun _ _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg

end OMA.R_oeis_a301925_R1_H2_R1_H1_R1

