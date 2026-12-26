import OMAReductions.R_oeis_a098464_R1

-- Credit: @ihor-sokoliuk
/-!
# Reflect the cancellation indices at a balanced exit

This refines the supply problem of the parent reduction
https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/reductions/oeis-a098464.R1.lean
using its lemma `numDvd`. Write j = p-a. The exit and every potential
blocker can be tested by summing inverses only up to the midpoint.
The square exit j = 0 and blocks with digit q-1 use empty sums.
-/

namespace OMA.R_oeis_a098464_R1_H1_R1

open Finset

/-- A short test over a prime field, valid also for the end indices. -/
def H1 : Prop :=
  ∀ p k : ℕ, Nat.Prime p → 2 < p → k < p →
    ((p : ℤ) ∣ (harmonic k).num ↔
      (∑ i ∈ Icc 1 (min k (p-1-k)), (i : ZMod p)⁻¹) = 0)

/-- Count directly in a finite rectangle. No assumption is made about
the number of blockers that hit the same point. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ X ≥ max M 3, X / (Nat.log 2 X)^2 <
    (((range X) ×ˢ Ico X (2*X)).filter fun z =>
      let j := z.1
      let p := z.2
      let a := p-j
      let n := a*p
      Nat.Prime p ∧ 2*j ≤ p ∧ (∑ i ∈ Icc 1 j, (i : ZMod p)⁻¹) = 0 ∧
      ∀ q ∈ Icc 3 (n/2), Nat.Prime q →
      ∀ e ∈ Icc 1 (p/2), ((p < q ∧ e = 1) ∨ (q < p ∧ 2 ≤ e)) →
      p < q^e → 2*q^e ≤ n → ∀ b ∈ Icc 2 (min (q-1) (a-1)),
      b*q^e ≤ n → n < (b+1)*q^e →
        (∑ i ∈ Icc 1 (min b (q-1-b)), (i : ZMod q)⁻¹) ≠ 0).card

theorem reflection (short : H1) {p k : ℕ} (hp : Nat.Prime p) (hp' : 2 < p) (hk : k < p) :
    (p : ℤ) ∣ (harmonic k).num ↔ (p : ℤ) ∣ (harmonic (p-1-k)).num := by
  rw [short p k hp hp' hk, short p (p-1-k) hp hp' (by omega),
    show p-1-(p-1-k) = k by omega, min_comm k]

theorem square (short : H1) {p : ℕ} (hp : Nat.Prime p) (hp' : 2 < p) :
    (p : ℤ) ∣ (harmonic (p-1)).num := by
  rw [short p (p-1) hp hp' (by omega)]
  simp

/-- An interval fixes both the leading digit and its exponent. -/
theorem in_block {n q e b : ℕ} (hq : Nat.Prime q) (hb : 1 ≤ b) (hbq : b < q)
    (lo : b*q^e ≤ n) (hi : n < (b+1)*q^e) :
    Nat.log q n = e ∧ n / q^e = b := by
  have pw := pow_pos hq.pos e
  have lower := (Nat.le_mul_of_pos_left (q^e) hb).trans lo
  have upper : n < q^(e+1) := by
    rw [pow_succ']
    exact hi.trans_le (Nat.mul_le_mul_right _ hbq)
  refine ⟨Nat.log_eq_of_pow_le_of_lt_pow lower upper, le_antisymm ?_ ?_⟩
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pw).mpr hi)
  exact (Nat.le_div_iff_mul_le pw).mpr lo

/-- A genuine obstruction never has digit one. In particular q=2
can be discarded before applying the short test. -/
theorem digit_two {q b : ℕ} (hq : Nat.Prime q) (hb : 1 ≤ b)
    (bad : (q : ℤ) ∣ (harmonic b).num) : 2 ≤ b := by
  by_contra! h
  have h1 : b = 1 := by omega
  subst b
  exact (Nat.prime_iff_prime_int.mp hq).not_dvd_one (by simpa [harmonic] using bad)

/-- A wider power with digit at least two has only two possible
locations relative to the exit prime. This also excludes q=p on squares. -/
theorem types {q p e a b : ℕ} (hq : Nat.Prime q) (hp : Nat.Prime p)
    (ha : a ≤ p) (hb : 2 ≤ b) (wide : p < q^e) (lo : b*q^e ≤ a*p) :
    q ≤ a*p/2 ∧ b < a ∧ ((p < q ∧ e = 1) ∨ (q < p ∧ 2 ≤ e)) := by
  have he : 1 ≤ e := by
    by_contra! h
    rw [show e = 0 by omega, pow_zero] at wide
    exact hp.one_lt.not_ge wide.le
  have qle : q ≤ q^e := by
    simpa using Nat.pow_le_pow_right hq.pos he
  have small : 2*q^e ≤ a*p := (Nat.mul_le_mul_right _ hb).trans lo
  have ba : b < a := by
    by_contra! h
    exact (Nat.mul_lt_mul_of_pos_left wide (by omega : 0 < b)).not_ge
      (lo.trans (Nat.mul_le_mul_right _ h))
  refine ⟨(Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega),ba,?_⟩
  rcases he.eq_or_lt with eq|lt
  · exact Or.inl ⟨by simpa [← eq] using wide,eq.symm⟩
  right
  refine ⟨?_,lt⟩
  by_contra! h
  have le : a*p ≤ q^e := calc
    a*p ≤ q*q := Nat.mul_le_mul (ha.trans h) h
    _ = q^2 := (sq _).symm
    _ ≤ q^e := Nat.pow_le_pow_right hq.pos lt
  omega

/-- The exponent can also be limited without extracting a logarithm.
For q ≥ 3, any possible obstruction has 2e strictly below p. -/
theorem exponent_bound {p q a e : ℕ} (hq : 3 ≤ q) (ha : a ≤ p) (small : 2*q^e ≤ a*p) :
    2*e < p := by
  have bound (k : ℕ) : (2*k)^2 < 2*3^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      by_cases h : 2 ≤ k
      · rw [pow_succ 3 k]
        nlinarith only [ih, h, Nat.mul_le_mul_right k h]
      interval_cases k <;> decide
  have lt : (2*e)^2 < p^2 := calc
    _ < 2*3^e := bound e
    _ ≤ 2*q^e := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hq _)
    _ ≤ a*p := small
    _ ≤ p*p := Nat.mul_le_mul_right p ha
    _ = p^2 := (sq p).symm
  by_contra! h
  exact lt.not_ge (Nat.pow_le_pow_left h _)

/-- Exact complement of the union of half-open blocker intervals. -/
theorem clear_iff (short : H1) {p a : ℕ} (hp : Nat.Prime p) (ha : a ≤ p) :
    let n := a*p
    (∀ q : ℕ, Nat.Prime q → q ≤ n → p < q ^ Nat.log q n →
      ¬ (q : ℤ) ∣ (harmonic (n / q ^ Nat.log q n)).num) ↔
    ∀ q ∈ Icc 3 (n/2), Nat.Prime q →
      ∀ e ∈ Icc 1 (p/2), ((p < q ∧ e = 1) ∨ (q < p ∧ 2 ≤ e)) →
      p < q^e → 2*q^e ≤ n → ∀ b ∈ Icc 2 (min (q-1) (a-1)),
      b*q^e ≤ n → n < (b+1)*q^e →
        (∑ i ∈ Icc 1 (min b (q-1-b)), (i : ZMod q)⁻¹) ≠ 0 := by
  intro n
  constructor
  · intro clear q hq pr e _ _ wide _ b hb lo hi
    obtain ⟨b2,bq⟩ := mem_Icc.mp hb
    have lt : b < q := by omega
    obtain ⟨elog,dig⟩ := in_block pr (by omega) lt lo hi
    have bounds := mem_Icc.mp hq
    have no := clear q pr (by omega)
    rw [elog,dig,short q b pr bounds.1 lt] at no
    exact no wide
  intro test q pr hq wide bad
  let e := Nat.log q n
  let b := n / q^e
  have pos : 0 < n := pr.pos.trans_le hq
  have pw := pow_pos pr.pos e
  have lo : b*q^e ≤ n := Nat.div_mul_le_self n _
  have hi : n < (b+1)*q^e := (Nat.lt_mul_div_succ n pw).trans_eq (mul_comm _ _)
  have lt : b < q := (Nat.div_lt_iff_lt_mul pw).mpr (by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self pr.one_lt _)
  have h1 : 1 ≤ b := Nat.div_pos (Nat.pow_log_le_self q pos.ne') pw
  have hb : 2 ≤ b := digit_two pr h1 bad
  obtain ⟨qle,ba,kind⟩ := types pr hp ha hb wide lo
  have hq3 : 2 < q := hb.trans_lt lt
  have small : 2*q^e ≤ a*p := (Nat.mul_le_mul_right _ hb).trans lo
  have lim := exponent_bound hq3 ha small
  have he : e ∈ Icc 1 (p/2) := mem_Icc.mpr ⟨by omega,by omega⟩
  exact test q (mem_Icc.mpr ⟨hq3,qle⟩) pr e he kind wide small b
    (mem_Icc.mpr ⟨hb,by omega⟩) lo hi ((short q b pr hq3 lt).mp bad)

/-- Reflecting the first coordinate preserves every cardinal threshold.
This works without any uniqueness assumption on the second coordinate. -/
theorem flip_count (P : ℕ × ℕ → Prop) (T : Finset (ℕ × ℕ)) (K : ℕ)
    (left : ∀ z, P z → z.1 ≤ z.2) (right : ∀ z ∈ T, z.1 ≤ z.2)
    (equiv : ∀ a p : ℕ, a ≤ p → (P (a,p) ↔ (p-a,p) ∈ T)) :
    (∃ S : Finset (ℕ × ℕ), K < S.card ∧ ∀ z ∈ S, P z) ↔ K < T.card := by
  let f : ℕ × ℕ → ℕ × ℕ := fun z => (z.2 - z.1, z.2)
  have inv (z : ℕ × ℕ) (h : z.1 ≤ z.2) : f (f z) = z :=
    Prod.ext (Nat.sub_sub_self h) rfl
  have size (A : Finset (ℕ × ℕ)) (hA : ∀ z ∈ A, z.1 ≤ z.2) :
      (A.image f).card = A.card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    exact (inv x (hA x hx)).symm.trans ((congrArg f eq).trans (inv y (hA y hy)))
  constructor
  · rintro ⟨S,hK,hS⟩
    have sub : S.image f ⊆ T := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (equiv _ _ (left x (hS x hx))).mp (hS x hx)
    exact hK.trans_le ((size S fun z hz => left z (hS z hz)).symm.le.trans (card_le_card sub))
  intro h
  refine ⟨T.image f,by rwa [size T right],?_⟩
  intro x hx
  obtain ⟨⟨j,p⟩,hj,rfl⟩ := mem_image.mp hx
  apply (equiv (p-j) p (Nat.sub_le _ _)).mpr
  rw [Nat.sub_sub_self (right _ hj)]
  exact hj

/-- Sharp threshold equivalence at a fixed scale, including every square exit. -/
theorem exact_count (short : H1) (X K : ℕ) (hx : 3 ≤ X) :
    (∃ S : Finset (ℕ × ℕ), K < S.card ∧ ∀ z ∈ S,
      let a := z.1
      let p := z.2
      X ≤ p ∧ p < 2*X ∧ Nat.Prime p ∧ 2 ≤ a ∧ a ≤ p ∧ p ≤ 2*a ∧
      (p : ℤ) ∣ (harmonic (a-1)).num ∧
      ∀ q : ℕ, Nat.Prime q → q ≤ a*p → p < q ^ Nat.log q (a*p) →
        ¬ (q : ℤ) ∣ (harmonic (a*p / q ^ Nat.log q (a*p))).num) ↔
    K < (((range X) ×ˢ Ico X (2*X)).filter fun z =>
      let j := z.1
      let p := z.2
      let a := p-j
      let n := a*p
      Nat.Prime p ∧ 2*j ≤ p ∧ (∑ i ∈ Icc 1 j, (i : ZMod p)⁻¹) = 0 ∧
      ∀ q ∈ Icc 3 (n/2), Nat.Prime q →
      ∀ e ∈ Icc 1 (p/2), ((p < q ∧ e = 1) ∨ (q < p ∧ 2 ≤ e)) →
      p < q^e → 2*q^e ≤ n → ∀ b ∈ Icc 2 (min (q-1) (a-1)),
      b*q^e ≤ n → n < (b+1)*q^e →
        (∑ i ∈ Icc 1 (min b (q-1-b)), (i : ZMod q)⁻¹) ≠ 0).card := by
  apply flip_count
  · intro z hz
    exact hz.2.2.2.2.1
  · intro z hz
    have small : 2*z.1 ≤ z.2 := (mem_filter.mp hz).2.2.1
    omega
  intro a p hap
  rw [mem_filter,mem_product,mem_range,mem_Ico]
  dsimp only
  rw [Nat.sub_sub_self hap]
  have test (hp : Nat.Prime p) (hp' : X ≤ p) (ha : 2 ≤ a) (bal : p ≤ 2*a) :
      (p : ℤ) ∣ (harmonic (a-1)).num ↔
      (∑ i ∈ Icc 1 (p-a), (i : ZMod p)⁻¹) = 0 := by
    obtain ⟨m,hm⟩ := hp.odd_of_ne_two (by omega)
    rw [short p (a-1) hp (by omega) (by omega),
      show min (a-1) (p-1-(a-1)) = p-a by omega]
  constructor
  · rintro ⟨xp,px,hp,ha,_,bal,h,w⟩
    exact ⟨⟨by omega,xp,px⟩,hp,by omega,(test hp xp ha bal).mp h,
      (clear_iff short hp hap).mp w⟩
  rintro ⟨⟨_,xp,px⟩,hp,bal,h,w⟩
  have ha : 2 ≤ a := by omega
  have ba : p ≤ 2*a := by omega
  exact ⟨xp,px,hp,ha,hap,ba,(test hp xp ha ba).mpr h,(clear_iff short hp hap).mpr w⟩

theorem criterion (short : H1) : OMA.R_oeis_a098464_R1.H1 ↔ H2 := by
  constructor
  · intro exits M
    obtain ⟨X,hX,S,hK,hS⟩ := exits (max M 3)
    exact ⟨X,hX,(exact_count short X _ (le_trans (le_max_right _ _) hX)).mp ⟨S,hK,hS⟩⟩
  intro count M
  obtain ⟨X,hX,h⟩ := count M
  exact ⟨X,le_trans (le_max_left _ _) hX,(exact_count short X _ (le_trans (le_max_right _ _) hX)).mpr h⟩

theorem main : H1 → H2 → OMA.R_oeis_a098464_R1.H1 :=
  fun short => (criterion short).mpr

end OMA.R_oeis_a098464_R1_H1_R1
