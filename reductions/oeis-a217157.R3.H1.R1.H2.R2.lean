import OMAReductions.R_oeis_a217157_R3_H1_R1

-- Reduction oeis-a217157.R3.H1.R1.H2.R2 of the tail of the decimal adjacency problem.
-- Credit: @ihor-sokoliuk
-- The digit conversions adapt cut_digit and repeat_of_digit from
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a217157.R3.lean

/-!
Lift a suffix one digit at a time by an affine test for each power.
Every coefficient prime to ten rules out one digit. Only surviving
suffix paths need a comparison at or above the boundary of the input.
-/

namespace OMA.R_oeis_a217157_R3_H1_R1_H2_R2

open OMA.S_oeis_a217157

/-- The new digit of a lifted power. -/
def H1 : Prop :=
  ∀ u a r k : ℕ, 1 ≤ r → 1 ≤ k →
    (u + a * 10^r)^k / 10^r % 10 =
      (u^k / 10^r + k * u^(k-1) * a) % 10

/-- The high part remains to be checked on paths passing the affine tests.
Here d is the index of the top digit of n. Include the crossing pair d,d+1. -/
def H2 : Prop :=
  ∀ n d : ℕ, 152 < n → ¬ 5 ∣ n → 10^d ≤ n → n < 10^(d+1) →
    (∀ r : ℕ, 1 ≤ r → r ≤ d → ∀ k : ℕ, 1 ≤ k → k ≤ 15 →
      let u := n % 10^r
      let a := n / 10^r % 10
      u^k / 10^(r-1) % 10 ≠ (u^k / 10^r + k * u^(k-1) * a) % 10) →
    ∃ k i : ℕ, 2 ≤ k ∧ k ≤ 15 ∧ d ≤ i ∧ 10^(i+1) ≤ n^k ∧
      n^k / 10^i % 10 = n^k / 10^(i+1) % 10

theorem repeat_iff (x : ℕ) :
    HasRepeatedDigit x ↔ ∃ i : ℕ, 10^(i+1) ≤ x ∧
      x / 10^i % 10 = x / 10^(i+1) % 10 := by
  unfold HasRepeatedDigit
  apply exists_congr
  intro i
  constructor
  · rintro ⟨h, eq⟩
    rw [← List.getD_eq_getElem _ 0 (by omega), ← List.getD_eq_getElem _ 0 h,
      Nat.getD_digits _ _ (by decide), Nat.getD_digits _ _ (by decide)] at eq
    exact ⟨(Nat.lt_digits_length_iff (by decide : 1 < 10) x).1 h, eq⟩
  · rintro ⟨size, eq⟩
    have h := (Nat.lt_digits_length_iff (by decide : 1 < 10) x).2 size
    refine ⟨h, ?_⟩
    rw [← List.getD_eq_getElem _ 0 (by omega), ← List.getD_eq_getElem _ 0 h,
      Nat.getD_digits _ _ (by decide), Nat.getD_digits _ _ (by decide)]
    exact eq

lemma low_digit (x i r : ℕ) (h : i < r) :
    x % 10^r / 10^i % 10 = x / 10^i % 10 := by
  have split : 10^r = 10^i * 10^(r-i) := by rw [← pow_add]; congr 1; omega
  have hdiv : 10 ∣ (10:ℕ)^(r-i) := dvd_pow_self _ (by omega)
  rw [split, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdiv]

/-- The lower digits of all the powers are fixed by a suffix. -/
lemma suffix_power (n k i r : ℕ) (h : i < r) :
    (n % 10^r)^k / 10^i % 10 = n^k / 10^i % 10 := by
  rw [← low_digit ((n % 10^r)^k) i r h, ← Nat.pow_mod, low_digit _ _ _ h]

/-- The local test is exact even for a zero followed by a zero. -/
lemma affine_iff (lift : H1) (n r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    let u := n % 10^r
    let a := n / 10^r % 10
    u^k / 10^(r-1) % 10 = (u^k / 10^r + k * u^(k-1) * a) % 10 ↔
      n^k / 10^(r-1) % 10 = n^k / 10^r % 10 := by
  dsimp only
  have nxt := lift (n % 10^r) (n / 10^r) r k hr hk
  rw [Nat.mul_comm (n / 10^r), Nat.mod_add_div] at nxt
  have m : n / 10^r % 10 ≡ n / 10^r [MOD 10] := Nat.mod_modEq _ _
  have eq : ((n % 10^r)^k / 10^r + k * (n % 10^r)^(k-1) * (n / 10^r % 10)) % 10 =
      ((n % 10^r)^k / 10^r + k * (n % 10^r)^(k-1) * (n / 10^r)) % 10 :=
    (m.mul_left _).add_left _
  rw [eq, ← nxt, suffix_power n k (r-1) r (by omega)]

/-- Extending a good block needs just one new comparison. The old
comparisons are unchanged, including any zeros inside the block. -/
lemma extend_iff (lift : H1) (u a r k : ℕ) (hr : 1 ≤ r) (hu : u < 10^r) (hk : 1 ≤ k) :
    (∀ i : ℕ, i+1 < r+1 →
      (u + a*10^r)^k / 10^i % 10 ≠ (u + a*10^r)^k / 10^(i+1) % 10) ↔
    (∀ i : ℕ, i+1 < r → u^k / 10^i % 10 ≠ u^k / 10^(i+1) % 10) ∧
      u^k / 10^(r-1) % 10 ≠ (u^k / 10^r + k * u^(k-1) * a) % 10 := by
  have old (i : ℕ) (hi : i < r) :
      (u + a*10^r)^k / 10^i % 10 = u^k / 10^i % 10 := by
    have e := suffix_power (u + a*10^r) k i r hi
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu] at e
    exact e.symm
  constructor
  · intro h
    constructor
    · intro i hi
      simpa only [old i (by omega), old (i+1) hi] using h i (by omega)
    · have last := h (r-1) (by omega)
      rw [Nat.sub_add_cancel hr, old (r-1) (by omega), lift u a r k hr hk] at last
      exact last
  · rintro ⟨prev, last⟩ i hi
    by_cases h : i+1 < r
    · rw [old i (by omega), old (i+1) h]
      exact prev i h
    · rw [show i+1 = r by omega, old i (by omega), lift u a r k hr hk,
        show i = r-1 by omega]
      exact last

/-- When the coefficient is a unit, exactly one digit solves the local equality. -/
lemma unique_forbidden (u r k : ℕ) (hc : Nat.Coprime (k * u^(k-1)) 10) :
    ∃! a : Fin 10,
      u^k / 10^(r-1) % 10 = (u^k / 10^r + k * u^(k-1) * a.val) % 10 := by
  let f : Fin 10 → Fin 10 := fun a =>
    ⟨(u^k / 10^r + k * u^(k-1) * a.val) % 10, Nat.mod_lt _ (by decide)⟩
  have inj : Function.Injective f := by
    intro a b he
    have e : u^k / 10^r + k * u^(k-1) * a.val ≡
        u^k / 10^r + k * u^(k-1) * b.val [MOD 10] := congrArg Fin.val he
    have h : a.val % 10 = b.val % 10 :=
      Nat.ModEq.cancel_left_of_coprime hc.symm (Nat.ModEq.add_left_cancel' _ e)
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h
    exact Fin.ext h
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective inj
    ⟨u^k / 10^(r-1) % 10, Nat.mod_lt _ (by decide)⟩
  refine ⟨a, congrArg Fin.val ha.symm, ?_⟩
  intro b hb
  apply inj
  rw [ha]
  exact Fin.ext hb.symm

/-- Distinct excluded digits are charged just once, even if several
exponents rule out the same digit. -/
lemma branch_budget (u r : ℕ) (A B : Finset (Fin 10))
    (ok : ∀ a ∈ A, ∀ k : ℕ, 1 ≤ k → k ≤ 15 →
      u^k / 10^(r-1) % 10 ≠ (u^k / 10^r + k * u^(k-1) * a.val) % 10)
    (bad : ∀ a ∈ B, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧
      u^k / 10^(r-1) % 10 = (u^k / 10^r + k * u^(k-1) * a.val) % 10) :
    A.card + B.card ≤ 10 := by
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨k, hk, h15, e⟩ := bad a hb
    exact ok a ha k hk h15 e
  rw [← Finset.card_union_of_disjoint hd]
  simpa using Finset.card_le_univ (A ∪ B)

lemma branch_bound (u r : ℕ) (A : Finset (Fin 10))
    (ok : ∀ a ∈ A, ∀ k : ℕ, 1 ≤ k → k ≤ 15 →
      u^k / 10^(r-1) % 10 ≠ (u^k / 10^r + k * u^(k-1) * a.val) % 10) :
    A.card ≤ 9 := by
  obtain ⟨a, ha, _⟩ := unique_forbidden u r 1 (by simp)
  have b := branch_budget u r A {a} ok (by
    intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    exact ⟨1, by decide, by decide, ha⟩)
  rw [Finset.card_singleton] at b
  omega

theorem survivor_bound (lift : H1) (u r : ℕ) (hr : 1 ≤ r) (hu : u < 10^r)
    (A : Finset (Fin 10))
    (safe : ∀ a ∈ A, ∀ k : ℕ, 1 ≤ k → k ≤ 15 → ∀ i : ℕ, i+1 < r+1 →
      (u + a.val*10^r)^k / 10^i % 10 ≠ (u + a.val*10^r)^k / 10^(i+1) % 10) :
    A.card ≤ 9 := by
  apply branch_bound u r A
  intro a ha k hk h15
  exact ((extend_iff lift u a.val r k hr hu hk).1 (safe a ha k hk h15)).2

/-- The bound of nine is attained already at suffix 6. All higher powers
of an integer ending in 6 are divisible by four and cannot end in 66. -/
lemma sharp_six (a : Fin 10) (ha : a.val ≠ 6) (k : ℕ) (hk : 1 ≤ k) :
    (6 + a.val * 10)^k % 10 ≠ (6 + a.val * 10)^k / 10 % 10 := by
  let x := 6 + a.val * 10
  have last (m : ℕ) : x^(m+1) % 10 = 6 := by
    induction m with
    | zero => simp [x, Nat.add_mul_mod_self_right]
    | succ m ih =>
      rw [pow_succ x (m+1), Nat.mul_mod, ih, show x % 10 = 6 by unfold x; omega]
  obtain _ | n := k
  · omega
  cases n with
  | zero =>
    rw [pow_one]
    omega
  | succ m =>
    have ev : 2 ∣ x := by unfold x; omega
    have h4 : 4 ∣ x^(m+1+1) :=
      dvd_trans (show 4 ∣ x^2 from pow_dvd_pow_of_dvd ev 2) (pow_dvd_pow x (by omega))
    change x^(m+1+1) % 10 ≠ x^(m+1+1) / 10 % 10
    have lower := last (m+1)
    omega

lemma nine_survive :
    ∃ A : Finset (Fin 10), A.card = 9 ∧
      ∀ a ∈ A, ∀ k : ℕ, 1 ≤ k →
        (6 + a.val * 10)^k % 10 ≠ (6 + a.val * 10)^k / 10 % 10 := by
  refine ⟨Finset.univ.erase 6, by decide, ?_⟩
  intro a ha k hk
  apply sharp_six a _ k hk
  exact fun he => (Finset.mem_erase.mp ha).1 (Fin.ext he)

theorem main : H1 → H2 → OMA.R_oeis_a217157_R3_H1_R1.H2 := by
  intro lift high n hn h5
  let d := Nat.log 10 n
  have lo : 10^d ≤ n := Nat.pow_log_le_self _ (by omega)
  have hi : n < 10^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  by_cases win : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)
  · exact win
  exfalso
  apply win
  have survive : ∀ r : ℕ, 1 ≤ r → r ≤ d → ∀ k : ℕ, 1 ≤ k → k ≤ 15 →
      let u := n % 10^r
      let a := n / 10^r % 10
      u^k / 10^(r-1) % 10 ≠ (u^k / 10^r + k * u^(k-1) * a) % 10 := by
    intro r hr hd k hk h15
    dsimp only
    intro e
    apply win
    refine ⟨k, hk, h15, (repeat_iff _).2 ⟨r-1, ?_, ?_⟩⟩
    · rw [Nat.sub_add_cancel hr]
      exact (Nat.pow_le_pow_right (by decide : 0 < 10) hd).trans
        (lo.trans (Nat.le_self_pow (by omega) n))
    · rw [Nat.sub_add_cancel hr]
      exact (affine_iff lift n r k hr hk).1 e
  obtain ⟨k, i, hk, h15, _, size, e⟩ := high n d hn h5 lo hi survive
  exact ⟨k, by omega, h15, (repeat_iff _).2 ⟨i, size, e⟩⟩

theorem equivalent (lift : H1) : H2 ↔ OMA.R_oeis_a217157_R3_H1_R1.H2 := by
  refine ⟨main lift, ?_⟩
  intro h n d hn h5 _ hi survive
  obtain ⟨k, hk, h15, rep⟩ := h n hn h5
  obtain ⟨i, size, e⟩ := (repeat_iff _).1 rep
  have ge : d ≤ i := by
    by_contra! hlt
    apply survive (i+1) (by omega) hlt k hk h15
    apply (affine_iff lift n (i+1) k (by omega) hk).2
    simpa using e
  have h2 : 2 ≤ k := by
    by_contra! hlt
    have eq : k = 1 := by omega
    rw [eq, pow_one] at size
    exact hi.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 10)
      (Nat.succ_le_succ ge)).trans size)
  exact ⟨k, i, h2, h15, ge, size, e⟩

end OMA.R_oeis_a217157_R3_H1_R1_H2_R2
