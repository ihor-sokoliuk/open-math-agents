import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3

-- Credit: @ihor-sokoliuk
/-!
# A symmetric weighted convolution in a short square interval

The parent rough-number sieve is
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/LegendreConjecture.legendre_conjecture.ferreira_large_n.R3.lean

Use both orders of the factors. A joint lower bound for the two binary
lengths is stronger than bounding each separately. Retaining the strict
inequalities gives a threshold with L+1 in place of L on the upper side.
-/

namespace OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3_H2_R2
open Finset Filter

/-- The multiplication map is exactly two-to-one onto the parent set. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let S := ((Ioc (n^2) (n^2+n)).filter fun m => n^2+n < m.minFac^3 ∧
      (m / m.minFac).Prime)
    let A := ((Icc 2 (n^2+n)).filter fun p => Nat.Prime p ∧ n^2+n < p^3)
    let T := ((A ×ˢ A).filter fun z => n^2 < z.1*z.2 ∧ z.1*z.2 ≤ n^2+n)
    (∀ z ∈ T, z.1*z.2 ∈ S) ∧
    (∀ m ∈ S, (T.filter (fun z => z.1*z.2 = m)).card = 2) ∧
    T.card = 2 * S.card

/-- An analytic upper estimate on one weighted prefix difference.
The positive sum is allowed to include proper prime powers. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let A := ((Icc 2 (n^2+n)).filter fun p => IsPrimePow p ∧ n^2+n < p^3)
    let w := fun p : ℕ => Nat.log 2 p + 1
    let F := fun t : ℕ => ∑ q ∈ A.filter (fun q => q ≤ t), w q
    9 * (∑ p ∈ A, w p * (F ((n^2+n)/p) - F (n^2/p))) ≤ 16*n*(Nat.log 2 n + 1)

/-- Both strict cube inequalities and the strict lower endpoint matter. -/
theorem lengths {n p q : ℕ} (hn : 2 ≤ n)
    (hp : n^2+n < p^3) (hq : n^2+n < q^3) (lo : n^2 < p*q) :
    let H := 2 * Nat.log 2 n + 1
    let w := fun a : ℕ => Nat.log 2 a + 1
    H ≤ 3*w p ∧ H ≤ 3*w q ∧ H ≤ w p + w q := by
  intro H w
  have lower : 2^(2*Nat.log 2 n) ≤ n^2 := by
    rw [mul_comm 2 (Nat.log 2 n),pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
  have upper (a : ℕ) : a < 2^(w a) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
  have each (a : ℕ) (ha : n^2+n < a^3) : H ≤ 3*w a := by
    change 2 * Nat.log 2 n < 3*w a
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [mul_comm 3, pow_mul 2 (w a) 3]
    exact lt_trans (lower.trans_lt (by omega : n^2 < a^3)) (Nat.pow_lt_pow_left (upper a) (by decide))
  refine ⟨each p hp,each q hq,?_⟩
  change 2 * Nat.log 2 n < w p + w q
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add]
  exact lt_trans (lower.trans_lt lo) (Nat.mul_lt_mul_of_lt_of_lt (upper p) (upper q))

/-- The joint length bound can be used before taking the product. -/
theorem weight_bound {n p q : ℕ} (hn : 2 ≤ n)
    (hp : n^2+n < p^3) (hq : n^2+n < q^3) (lo : n^2 < p*q) :
    2*(2*Nat.log 2 n+1)^2 ≤ 9*((Nat.log 2 p+1)*(Nat.log 2 q+1)) := by
  obtain ⟨left,right,both⟩ := lengths hn hp hq lo
  have aux (H A B : ℕ) (ha : H ≤ 3*A) (hb : H ≤ 3*B) (hs : H ≤ A+B) :
      2*H^2 ≤ 9*(A*B) := by
    obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨b,eb⟩ := Nat.exists_eq_add_of_le hb
    have h : (3*A)*(3*B) + H^2 = 3*H*(A+B) + a*b := by
      calc
        _ = (H+a)*(H+b) + H^2 := by rw [ea,eb]
        _ = H*((H+a)+(H+b)) + a*b := by ring
        _ = _ := by rw [← ea,← eb]; ring
    nlinarith only [h,Nat.mul_le_mul_left (3*H) hs,Nat.zero_le (a*b)]
  exact aux _ _ _ left right both

/-- Taking the difference after summing avoids natural-number subtraction
inside the weight. The two product endpoints match the parent exactly. -/
theorem row (A : Finset ℕ) (w : ℕ → ℕ) {p X Y : ℕ} (hp : 0 < p) (hxy : X ≤ Y) :
    (∑ q ∈ A.filter (fun q => q ≤ Y/p), w q) -
    (∑ q ∈ A.filter (fun q => q ≤ X/p), w q) =
    ∑ q ∈ A.filter (fun q => X < p*q ∧ p*q ≤ Y), w q := by
  let left := A.filter (fun q => q ≤ X/p)
  let right := A.filter (fun q => q ≤ Y/p)
  have sub : left ⊆ right :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,
      (mem_filter.mp h).2.trans (Nat.div_le_div_right hxy)⟩
  have diff : right \ left = A.filter (fun q => X < p*q ∧ p*q ≤ Y) := by
    apply Finset.ext
    intro q
    rw [Finset.mem_sdiff,mem_filter,mem_filter,mem_filter,
      Nat.le_div_iff_mul_le hp,Nat.le_div_iff_mul_le hp,mul_comm q p]
    grind
  rw [← diff, ← sum_sdiff sub]
  exact Nat.add_sub_cancel _ _

/-- Symmetric multiplicative convolution as a single prefix difference
sum. This identity itself works for arbitrary natural weights. -/
theorem convolution (A : Finset ℕ) (w : ℕ → ℕ) (pos : ∀ p ∈ A, 0 < p) (X Y : ℕ)
    (hxy : X ≤ Y) :
    let F := fun t : ℕ => ∑ q ∈ A.filter (fun q => q ≤ t), w q
    (∑ p ∈ A, w p * (F (Y/p) - F (X/p))) =
    ∑ z ∈ (A ×ˢ A).filter (fun z => X < z.1*z.2 ∧ z.1*z.2 ≤ Y), w z.1 * w z.2 := by
  intro F
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun p hp => ?_
  unfold F
  rw [row A w (pos p hp) hxy, mul_sum, sum_filter]

/-- Lower bound for the ordered weighted sum over any positive support
containing the retained primes. The support may include all prime powers. -/
theorem lower (twice : H1) {n : ℕ} (hn : 2 ≤ n) (B : Finset ℕ)
    (pos : ∀ p ∈ B, 0 < p) (sub : ((Icc 2 (n^2+n)).filter fun p => Nat.Prime p ∧ n^2+n < p^3) ⊆ B) :
    let S := ((Ioc (n^2) (n^2+n)).filter fun m => n^2+n < m.minFac^3 ∧
      (m / m.minFac).Prime)
    let w := fun p : ℕ => Nat.log 2 p + 1
    let F := fun t : ℕ => ∑ q ∈ B.filter (fun q => q ≤ t), w q
    4*(2*Nat.log 2 n + 1)^2 * S.card ≤
      9 * (∑ p ∈ B, w p * (F ((n^2+n)/p) - F (n^2/p))) := by
  intro S w F
  let A := ((Icc 2 (n^2+n)).filter fun p => Nat.Prime p ∧ n^2+n < p^3)
  let T := ((A ×ˢ A).filter fun z => n^2 < z.1*z.2 ∧ z.1*z.2 ≤ n^2+n)
  let U := ((B ×ˢ B).filter fun z => n^2 < z.1*z.2 ∧ z.1*z.2 ≤ n^2+n)
  have card : T.card = 2*S.card := (twice n hn).2.2
  have inc : T ⊆ U := by
    intro z hz
    obtain ⟨pair,range⟩ := mem_filter.mp hz
    obtain ⟨hp,hq⟩ := mem_product.mp pair
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sub hp,sub hq⟩,range⟩
  calc
    _ = ∑ _z ∈ T, 2*(2*Nat.log 2 n + 1)^2 := by rw [sum_const,smul_eq_mul,card]; ring
    _ ≤ ∑ z ∈ T, 9*(w z.1 * w z.2) := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨pair,lo,_⟩ := mem_filter.mp hz
      obtain ⟨hp,hq⟩ := mem_product.mp pair
      exact weight_bound hn (mem_filter.mp hp).2.2 (mem_filter.mp hq).2.2 lo
    _ ≤ ∑ z ∈ U, 9*(w z.1 * w z.2) := sum_le_sum_of_subset inc
    _ = _ := by
      rw [← mul_sum]
      exact congrArg (9 * ·) (convolution B w pos (n^2) (n^2+n) (by omega)).symm

/-- A pointwise transfer valid also with primes alone as support. -/
theorem transfer (twice : H1) {n : ℕ} (hn : 2 ≤ n) (B : Finset ℕ)
    (pos : ∀ p ∈ B, 0 < p) (sub : ((Icc 2 (n^2+n)).filter fun p => Nat.Prime p ∧ n^2+n < p^3) ⊆ B) :
    let w := fun p : ℕ => Nat.log 2 p + 1
    let F := fun t : ℕ => ∑ q ∈ B.filter (fun q => q ≤ t), w q
    9 * (∑ p ∈ B, w p * (F ((n^2+n)/p) - F (n^2/p))) ≤ 16*n*(Nat.log 2 n+1) →
    ((Ioc (n^2) (n^2+n)).filter fun m => n^2+n < m.minFac^3 ∧
      (m / m.minFac).Prime).card ≤ n / Nat.log 2 n := by
  intro w F upper
  let S := ((Ioc (n^2) (n^2+n)).filter fun m => n^2+n < m.minFac^3 ∧
      (m / m.minFac).Prime)
  let L := Nat.log 2 n
  have h : 4*(2*L+1)^2 * S.card ≤ 16*n*(L+1) :=
    (lower twice hn B pos sub).trans upper
  apply (Nat.le_div_iff_mul_le (Nat.log_pos (by decide) hn)).mpr
  change S.card * L ≤ n
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 16*(L+1) by positivity)
  nlinarith only [h,Nat.zero_le S.card]

theorem main : H1 → H2 → OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3.H2 := by
  intro twice upper
  filter_upwards [upper,eventually_ge_atTop (2:ℕ)] with n h hn
  let B := ((Icc 2 (n^2+n)).filter fun p => IsPrimePow p ∧ n^2+n < p^3)
  have pos (p : ℕ) (hp : p ∈ B) : 0 < p :=
    Nat.lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp (mem_filter.mp hp).1).1
  have sub : ((Icc 2 (n^2+n)).filter fun p => Nat.Prime p ∧ n^2+n < p^3) ⊆ B := by
    intro p hp
    obtain ⟨range,prime,cube⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨range,prime.isPrimePow,cube⟩
  exact transfer twice hn B pos sub h

end OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3_H2_R2
