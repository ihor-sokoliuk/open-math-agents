import OMAReductions.R_ScholzConjecture_scholz_conjecture_R1

-- Credit: @ihor-sokoliuk

/-! # Lifting a star chain on a proper factor

The parent by @jagong-cmu isolates exponents without optimal star chains.
Related steps by @galkatz373 and @pRizz address doubling and Hansen
schedules. Here a shortest chain for 2^m−1 supplies the initial block and
only the quotient k needs a star chain. We retain the exact cost of that
initial block, allowing savings even when the ordinary length budget fails. -/

namespace OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R3

/-- A star chain of r steps on k combines k blocks of m bits at cost
m(k−1)+r, on top of the cost of the seed. -/
def H1 : Prop :=
  ∀ m k r : ℕ, 0 < m → 0 < k →
    ∀ cs : List ℕ, IsAdditionChain cs → cs.getLast? = some k → cs.length = r + 1 →
    (∀ (i : ℕ) (hi : i + 1 < cs.length), ∃ j ∈ cs, cs[i + 1] = cs[i] + j) →
    additionChainLength (2^(m*k)-1) ≤ additionChainLength (2^m-1) + m*(k-1) + r

/-- The residual problem excludes both ordinary factor length equality
and the more general case where savings on the seed cover a deficit. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    ¬ (∃ cs : List ℕ, IsAdditionChain cs ∧ cs.getLast? = some n ∧
      cs.length = additionChainLength n + 1 ∧
      ∀ (i : ℕ) (hi : i + 1 < cs.length), ∃ j ∈ cs, cs[i + 1] = cs[i] + j) →
    (∀ m k r : ℕ, 1 < m → 1 < k → n = m*k →
      ∀ cs : List ℕ, IsAdditionChain cs → cs.getLast? = some k → cs.length = r + 1 →
      (∀ (i : ℕ) (hi : i + 1 < cs.length), ∃ j ∈ cs, cs[i + 1] = cs[i] + j) →
      additionChainLength n < additionChainLength m + r ∧
      n-1 + additionChainLength n < additionChainLength (2^m-1) + m*(k-1) + r) →
    additionChainLength (2^n-1) ≤ n-1 + additionChainLength n

lemma seed_one : additionChainLength 1 = 0 :=
  Nat.le_zero.mp (additionChainLength_le [1] (by decide) rfl rfl)

/-- Unit blocks recover the star-chain case without a separate hypothesis. -/
lemma star_bound (block : H1) (k r : ℕ) (hk : 0 < k) (cs : List ℕ)
    (hc : IsAdditionChain cs) (hl : cs.getLast? = some k) (hr : cs.length = r+1)
    (hs : ∀ (i : ℕ) (hi : i + 1 < cs.length), ∃ j ∈ cs, cs[i + 1] = cs[i] + j) :
    additionChainLength (2^k-1) ≤ k-1 + r := by
  have h := block 1 k r (by decide) hk cs hc hl hr hs
  simpa only [one_mul, pow_one, show (2 : ℕ)-1 = 1 from rfl, seed_one, zero_add] using h

/-- The slack of any seed bound is preserved through a star lift. -/
lemma with_savings (block : H1) {m k r s : ℕ} (hm : 0 < m) (hk : 0 < k)
    (cs : List ℕ) (hc : IsAdditionChain cs) (hl : cs.getLast? = some k)
    (hr : cs.length = r+1)
    (hs : ∀ (i : ℕ) (hi : i + 1 < cs.length), ∃ j ∈ cs, cs[i + 1] = cs[i] + j)
    (seed : additionChainLength (2^m-1) + s ≤ m-1 + additionChainLength m) :
    additionChainLength (2^(m*k)-1) + s ≤ m*k-1 + (additionChainLength m + r) := by
  have h := block m k r hm hk cs hc hl hr hs
  have hmk : m ≤ m*k := Nat.le_mul_of_pos_right m hk
  rw [Nat.mul_sub_left_distrib, Nat.mul_one] at h
  omega

theorem necessary (orig : OMA.R_ScholzConjecture_scholz_conjecture_R1.H2) : H2 :=
  fun n hn h _ => orig n hn h

/-- Induction is on all positive exponents, since the seed exponent
may itself have an optimal star chain. -/
theorem all_exponents (block : H1) (residual : H2) (n : ℕ) (hn : 0 < n) :
    additionChainLength (2^n-1) ≤ n-1 + additionChainLength n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra fail
    apply fail
    apply residual n hn
    · rintro ⟨cs, hc, hl, hr, hs⟩
      exact fail (star_bound block n _ hn cs hc hl hr hs)
    · intro m k r hm hk he cs hc hl hr hs
      have hm0 : 0 < m := by omega
      have hk0 : 0 < k := by omega
      have hmn : m < n := by
        rw [he]
        simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hk hm0
      have seed := ih m hmn hm0
      have lifted := with_savings block (s := 0) hm0 hk0 cs hc hl hr hs (by simpa using seed)
      have raw := block m k r hm0 hk0 cs hc hl hr hs
      rw [← he] at lifted raw
      constructor <;> omega

theorem main : H1 → H2 → OMA.R_ScholzConjecture_scholz_conjecture_R1.H2 := by
  intro block residual n hn _
  exact all_exponents block residual n hn

end OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R3
