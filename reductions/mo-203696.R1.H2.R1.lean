import OMAReductions.R_mo_203696_R1

/-!
Two divisor moments suffice for the power-saving exceptional-set bound.
The estimates can be proved on distinct power scales. We synchronize those
scales only after fixing a common exponent for the size of the words.
-/

namespace OMA.R_mo_203696_R1_H2_R1
open Finset OMA.S_mo_203696

/-- The sum of truncated, weighted divisor counts is the first moment
of q times the number of words divisible by q. -/
lemma first_moment (I W : Finset ℕ) :
    (∑ m ∈ W, ∑ q ∈ I, if q ∣ m then q else 0) =
      ∑ q ∈ I, q * (W.filter (fun m => q ∣ m)).card := by
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]

/-- The second moment counts common divisors of ordered pairs,
including the diagonal. -/
lemma second_moment (I W : Finset ℕ) :
    (∑ z ∈ W ×ˢ W, ∑ q ∈ I, if q ∣ Nat.gcd z.1 z.2 then q^2 else 0) =
      ∑ q ∈ I, (q * (W.filter (fun m => q ∣ m)).card)^2 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  have fac : ((W ×ˢ W).filter (fun z => q ∣ Nat.gcd z.1 z.2)) =
      (W.filter (fun m => q ∣ m)) ×ˢ (W.filter (fun m => q ∣ m)) := by
    ext z
    simp only [mem_filter, mem_product, Nat.dvd_gcd_iff]
    tauto
  rw [← sum_filter, fac, sum_const, card_product, smul_eq_mul]
  ring

/-- A counting form of the second-moment bound. A missing modulus
contributes the full square of the reference count m. -/
lemma missed_mass (I : Finset ℕ) (Y : ℕ → ℕ) (m : ℕ) :
    2 * m * (∑ q ∈ I, Y q) + (I.filter (fun q => Y q = 0)).card * m^2 ≤
      (∑ q ∈ I, (Y q)^2) + I.card * m^2 := by
  have h (q : ℕ) :
      2 * m * Y q + (if Y q = 0 then m^2 else 0) ≤ (Y q)^2 + m^2 := by
    by_cases he : Y q = 0
    · simp [he]
    · rw [if_neg he, add_zero, add_comm]
      exact two_mul_le_add_sq m (Y q)
  have hs := sum_le_sum (s := I) (fun q _ => h q)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_filter, sum_const,
    sum_const, smul_eq_mul, smul_eq_mul] at hs
  exact hs

lemma exceptional_count (I W : Finset ℕ) (R : ℕ) (hw : 0 < W.card)
    (h₁ : 4 * I.card * W.card ≤ 4 * (∑ m ∈ W, ∑ q ∈ I, if q ∣ m then q else 0) + R * W.card)
    (h₂ : 2 * (∑ z ∈ W ×ˢ W, ∑ q ∈ I, if q ∣ Nat.gcd z.1 z.2 then q^2 else 0) ≤ (2 * I.card + R) * W.card^2) :
    ∃ E : Finset ℕ, E.card ≤ R ∧ ∀ q ∈ I, q ∉ E → ∃ m ∈ W, q ∣ m := by
  rw [first_moment] at h₁
  rw [second_moment] at h₂
  let Y (q : ℕ) := q * (W.filter (fun m => q ∣ m)).card
  let E := I.filter (fun q => Y q = 0)
  change 4 * I.card * W.card ≤ 4 * (∑ q ∈ I, Y q) + R * W.card at h₁
  change 2 * (∑ q ∈ I, (Y q)^2) ≤ (2 * I.card + R) * W.card^2 at h₂
  have hm : 2 * W.card * (∑ q ∈ I, Y q) + E.card * W.card^2 ≤
      (∑ q ∈ I, (Y q)^2) + I.card * W.card^2 := missed_mass I Y W.card
  refine ⟨E,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (pow_pos hw 2)
    nlinarith only [Nat.mul_le_mul_right W.card h₁, h₂, hm]
  · intro q hq he
    have hn : (W.filter (fun m => q ∣ m)).card ≠ 0 := by
      intro h
      exact he (mem_filter.mpr ⟨hq,by simp [Y,h]⟩)
    obtain ⟨m,h⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    exact ⟨m,mem_filter.mp h⟩

/-- Align independent power scales. The first estimate can be evaluated
at T^(e+1), the second at T^(d+1), within the same exception budget. -/
lemma align (T d e : ℕ) (ht : 1 ≤ T) :
    let D := d*e + d + e
    (T^(e+1))^(d+1) = T^(D+1) ∧ (T^(d+1))^(e+1) = T^(D+1) ∧
    (T^(e+1))^d ≤ T^D ∧ (T^(d+1))^e ≤ T^D := by
  intro D
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  refine ⟨congrArg (T^·) ?_,congrArg (T^·) ?_, Nat.pow_le_pow_right ht ?_,
    Nat.pow_le_pow_right ht ?_⟩
  all_goals dsimp only [D]; nlinarith

/-- First divisor moment, with a power saving for all sufficiently large
word exponents. The saving and threshold may depend on the exponent. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ a₀ : ℕ, ∀ a ≥ a₀,
  ∃ d T₀ : ℕ, ∀ T ≥ T₀,
  let X := T^(d+1)
  let I := (Icc 1 X).filter (fun q => p.Coprime q)
  let W := (Icc 1 (X^a)).filter (fun m => ∀ b ∈ Nat.digits p m, b ≤ 1)
  4 * I.card * W.card ≤ 4 * (∑ m ∈ W, ∑ q ∈ I, if q ∣ m then q else 0) + T^d * W.card

/-- Weighted common-divisor bound at arbitrarily large word exponents.
The power saving is independent of the one used for the first moment. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ a₀ : ℕ, ∃ a ≥ a₀,
  ∃ e T₀ : ℕ, ∀ T ≥ T₀,
  let X := T^(e+1)
  let I := (Icc 1 X).filter (fun q => p.Coprime q)
  let W := (Icc 1 (X^a)).filter (fun m => ∀ b ∈ Nat.digits p m, b ≤ 1)
  2 * (∑ z ∈ W ×ˢ W, ∑ q ∈ I, if q ∣ Nat.gcd z.1 z.2 then q^2 else 0) ≤ (2 * I.card + T^e) * W.card^2

theorem main : H1 → H2 → OMA.R_mo_203696_R1.H2 := by
  intro h₁ h₂ p hp hp₅
  obtain ⟨a₀,hfirst⟩ := h₁ p hp hp₅
  obtain ⟨a,ha,e,U,second⟩ := h₂ p hp hp₅ a₀
  obtain ⟨d,V,first⟩ := hfirst a ha
  let D := d*e + d + e
  refine ⟨(D+1)*a,D,max 1 (max U V),?_⟩
  intro T hT
  have ht : 1 ≤ T := (le_max_left _ _).trans hT
  have hu : U ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hv : V ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have big (s : ℕ) : T ≤ T^(s+1) := by
    simpa only [pow_one] using (Nat.pow_le_pow_right ht (show 1 ≤ s+1 by omega))
  obtain ⟨hf,hg,hd,he⟩ := align T d e ht
  let X := T^(D+1)
  let I := (Icc 1 X).filter (fun q => p.Coprime q)
  let W := (Icc 1 (X^a)).filter (fun m => ∀ b ∈ Nat.digits p m, b ≤ 1)
  have hleft := first (T^(e+1)) (hv.trans (big e))
  have hright := second (T^(d+1)) (hu.trans (big d))
  rw [hf] at hleft
  rw [hg] at hright
  have hl : 4 * I.card * W.card ≤ 4 * (∑ m ∈ W, ∑ q ∈ I, if q ∣ m then q else 0) + T^D * W.card :=
    le_trans hleft (Nat.add_le_add_left (Nat.mul_le_mul_right W.card hd) _)
  have hr : 2 * (∑ z ∈ W ×ˢ W, ∑ q ∈ I, if q ∣ Nat.gcd z.1 z.2 then q^2 else 0) ≤ (2 * I.card + T^D) * W.card^2 :=
    le_trans hright (Nat.mul_le_mul_right (W.card^2) (Nat.add_le_add_left he _))
  have hw : 0 < W.card := by
    have hX : 1 ≤ X := ht.trans (big D)
    have hi : 1 ≤ X^a := Nat.one_le_pow a X hX
    apply card_pos.mpr
    refine ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hi⟩,?_⟩⟩
    simp [Nat.digits_of_lt p 1 one_ne_zero hp.one_lt]
  obtain ⟨E,hE,good⟩ := exceptional_count I W (T^D) hw hl hr
  refine ⟨E,hE,?_⟩
  intro q hq hqX hc hout
  have hqI : q ∈ I := mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,hqX⟩,hc⟩
  obtain ⟨m,hm,hdiv⟩ := good q hqI hout
  obtain ⟨hrange,hdig⟩ := mem_filter.mp hm
  obtain ⟨hpos,hle⟩ := mem_Icc.mp hrange
  right
  rw [pow_mul]
  exact ⟨m,hpos,hle,hdig,hdiv⟩

end OMA.R_mo_203696_R1_H2_R1
