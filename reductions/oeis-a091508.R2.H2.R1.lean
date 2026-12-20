import OMAReductions.R_oeis_a091508_R2

/-!
# Accelerating between divisions in the A091508 recurrence

Here t=j+1 is actual time at state b n j. The next divisor uses t+1.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a091508_R2_H2_R1
open OMA.S_oeis_a091508

/-- For the reachable states satisfying both bounds x+18≤3t and 2x≤5t, just after division in the sharper strip,
iterate the modulus-60 rule until it crosses the diagonal or its
time and value have a common factor greater than 5. -/
def H1 : Prop := ∀ n a : ℕ, 0<n → Nat.gcd (a+2) (b n a)≠1 →
  4≤a+2 → a+2<b n (a+1) → b n (a+1)+18≤3*(a+2) → 2*b n (a+1)≤5*(a+2) →
  let u : ℕ → ℕ := Nat.rec (b n (a+1)) (fun i x =>
    let d := Nat.gcd (Nat.gcd (a+3+i) x) 60
    if d=1 then x+(a+3+i) else x/d)
  ∃ i : ℕ, u i≤a+2+i ∨ 5<Nat.gcd (a+3+i) (u i)

/-- Exact equivalence of the two exits with true diagonal crossing.
The update of the auxiliary trajectory uses only the small gcd. -/
def H2 : Prop := ∀ n j : ℕ, 4≤j+1 → b n j+18≤3*(j+1) →
  let u : ℕ → ℕ := Nat.rec (b n j) (fun i x =>
    let d := Nat.gcd (Nat.gcd (j+2+i) x) 60
    if d=1 then x+(j+2+i) else x/d)
  (∃ i : ℕ, u i≤j+1+i ∨ 5<Nat.gcd (j+2+i) (u i)) ↔
    ∃ k≥j, b n k≤k+1

/-- The parity argument and four-update bound are adapted from @perturbedmuffin, R2. -/
theorem odd_of_even_coprime {t x : ℕ} (ht : t % 2 = 0) (h : t.gcd x = 1) :
    x % 2 = 1 := by
  by_contra hx
  have hd : 2 ∣ t.gcd x := Nat.dvd_gcd (by omega) (by omega)
  omega

/-- Two consecutive even update times cannot both add if the intervening odd update adds. -/
theorem division_in_four (n j : ℕ) : ∃ q ≤ 3, Nat.gcd (j+q+2) (b n (j+q)) ≠ 1 := by
  by_contra h
  have hc (q : ℕ) (hq : q ≤ 3) : Nat.gcd (j + q + 2) (b n (j + q)) = 1 := by
    by_contra hq'
    exact h ⟨q, hq, hq'⟩
  have hadd (q : ℕ) (hq : q ≤ 3) : b n (j + q + 1) = b n (j + q) + (j + q + 2) := by
    rw [b, if_pos (hc q hq)]
  by_cases he : j % 2 = 0
  · have h₀ := odd_of_even_coprime (by omega) (hc 0 (by decide))
    have h₂ := odd_of_even_coprime (by omega) (hc 2 (by decide))
    have ha₀ := hadd 0 (by decide)
    have ha₁ := hadd 1 (by decide)
    simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at h₀ h₂ ha₀ ha₁
    omega
  · have h₁ := odd_of_even_coprime (by omega) (hc 1 (by decide))
    have h₃ := odd_of_even_coprime (by omega) (hc 3 (by decide))
    have ha₁ := hadd 1 (by decide)
    have ha₂ := hadd 2 (by decide)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h₁ h₃ ha₁ ha₂
    omega


/-- Take the first division after a state at index j. -/
theorem first_division (n j : ℕ) : ∃ q ≤ 3,
    (∀ i<q, Nat.gcd (j+i+2) (b n (j+i))=1) ∧ Nat.gcd (j+q+2) (b n (j+q))≠1 := by
  obtain ⟨q,hq,h⟩ := division_in_four n j
  have ex : ∃ i, Nat.gcd (j+i+2) (b n (j+i))≠1 := ⟨q,h⟩
  refine ⟨Nat.find ex,(Nat.find_min' ex h).trans hq,?_,Nat.find_spec ex⟩
  intro i hi; exact not_not.mp (Nat.find_min ex hi)

/-- Twice the predivision capital after q additions. State index j corresponds
to actual time j+1 and the first amount added is j+2. -/
theorem addition_block (n j q : ℕ)
    (adds : ∀ i<q, Nat.gcd (j+i+2) (b n (j+i))=1) :
    2*b n (j+q)=2*b n j+2*q*(j+1)+q*(q+1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have earlier := ih (fun i hi => adds i (by omega))
    have h := adds q (by omega)
    rw [←Nat.add_assoc,b,if_pos h]
    nlinarith only [earlier]

/-- Exact product with the divisor at the next step. -/
theorem division_product {n i : ℕ} (hd : Nat.gcd (i+2) (b n i)≠1) :
    let d := Nat.gcd (i+2) (b n i)
    2≤d ∧ d*b n (i+1)=b n i := by
  intro d
  have pos : 0<d := Nat.gcd_pos_of_pos_left _ (by omega)
  refine ⟨by dsimp [d] at *; omega,?_⟩
  rw [b,if_neg hd]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

/-- After q additions and a division, the positive excess over 3t−18 loses
at least half its size. The extremal case is q=3, divisor 2. -/
theorem block_halving {n j q : ℕ} (time : 4≤j+1) (hq : q≤3)
    (adds : ∀ i<q, Nat.gcd (j+i+2) (b n (j+i))=1)
    (hd : Nat.gcd (j+q+2) (b n (j+q))≠1) :
    2*(b n (j+q+1)+18-3*(j+q+2)) ≤ b n j+18-3*(j+1) := by
  have pre := addition_block n j q adds
  obtain ⟨two,prod⟩ := division_product hd
  have halves := (Nat.mul_le_mul_right (b n (j+q+1)) two).trans prod.le
  interval_cases q <;> simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMul,
    Nat.zero_mul,Nat.one_mul,Nat.mul_one,Nat.mul_zero] at * <;> omega

/-- If the quotient stays above the diagonal, its divisor is at most q+2. -/
theorem small_divisor {n j q : ℕ} (strip : b n j≤3*(j+1)) (hq : q≤3)
    (adds : ∀ i<q, Nat.gcd (j+i+2) (b n (j+i))=1)
    (hd : Nat.gcd (j+q+2) (b n (j+q))≠1)
    (above : j+q+2<b n (j+q+1)) :
    Nat.gcd (j+q+2) (b n (j+q))≤q+2 := by
  have pre := addition_block n j q adds
  obtain ⟨_,prod⟩ := division_product hd
  by_contra! big
  have bound := (Nat.mul_le_mul_right (b n (j+q+1)) big).trans prod.le
  interval_cases q <;> simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMul,
    Nat.zero_mul,Nat.one_mul,Nat.mul_one,Nat.mul_zero] at * <;> omega

/-- At any initial size one eventually enters the sharper strip at a
postdivision state. The initial bound 5t is not required. -/
theorem enter_strip (n j : ℕ) : ∃ a≥j, Nat.gcd (a+2) (b n a)≠1 ∧
    4≤a+2 ∧ b n (a+1)+18≤3*(a+2) := by
  have reach (E : ℕ) : ∀ s : ℕ, 4 ≤ s+1 → b n s+18-3*(s+1)≤E →
      ∃ a≥s, Nat.gcd (a+2) (b n a)≠1 ∧ 4≤a+2 ∧ b n (a+1)+18≤3*(a+2) := by
    induction E using Nat.strong_induction_on with
    | h E ih =>
      intro s time size
      obtain ⟨q,q3,adds,div⟩ := first_division n s
      have halves := block_halving time q3 adds div
      let nextIndex := s+q+1
      let e' := b n nextIndex+18-3*(nextIndex+1)
      have le : 2*e'≤E := halves.trans size
      by_cases zero : e'=0
      · refine ⟨s+q,by omega,div,by omega,?_⟩
        dsimp [e',nextIndex] at zero; omega
      · obtain ⟨a,ha,d,t,small⟩ := ih e' (by omega) nextIndex (by dsimp [nextIndex]; omega) (Nat.le_refl _)
        exact ⟨a,by dsimp [nextIndex] at ha; omega,d,t,small⟩
  obtain ⟨a,ha,d,t,small⟩ := reach _ (j+3) (by omega) (Nat.le_refl _)
  exact ⟨a,by omega,d,t,small⟩

/-- In a diagonal-avoiding suffix starting in the sharp strip, all
update divisors (including 1 for an addition) are at most five. -/
theorem tail_divisors (n k : ℕ) : ∀ j : ℕ, 4≤j+1 → b n j+18≤3*(j+1) →
    (∀ i≥j, i+1 < b n i) → Nat.gcd (j+k+2) (b n (j+k))≤5 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro j time strip above
    obtain ⟨q,q3,adds,div⟩ := first_division n j
    rcases lt_trichotomy k q with early|eq|late
    · rw [adds k early]; decide
    · subst k
      have ad := above (j+q+1) (by omega)
      have bound := small_divisor (by omega : b n j≤3*(j+1)) q3 adds div ad
      omega
    · let s := j+q+1
      let k' := k-(q+1)
      have cover : s+k'=j+k := by dsimp [s,k']; omega
      have halves := block_halving time q3 adds div
      have small : b n s+18≤3*(s+1) := by dsimp [s]; omega
      have cell := ih k' (by dsimp [k']; omega) s (by dsimp [s]; omega) small
        (fun i hi => above i (by dsimp [s] at hi; omega))
      simpa only [cover] using cell

/-- Six worst blocks (three additions and a halving) cannot occur in a
row. Modulo 3 each such block advances the time by one and negates the
value. The first two additions already give incompatible requirements. -/
theorem no_six_worst (n j : ℕ) : ¬ ∀ k<6,
    (∀ i<3, Nat.gcd (j+4*k+i+2) (b n (j+4*k+i))=1) ∧
      Nat.gcd (j+4*k+3+2) (b n (j+4*k+3))=2 := by
  intro worst
  let t : ZMod 3 := (j:ZMod 3)+1
  let X (k : ℕ) : ZMod 3 := (b n (j+4*k):ZMod 3)
  have phase (k : ℕ) (hk : k≤6) : X k=(-1)^k*X 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨adds,div⟩ := worst k (by omega)
      have pre := addition_block n (j+4*k) 3 adds
      obtain ⟨_,eq⟩ := division_product (show Nat.gcd (j+4*k+3+2) (b n (j+4*k+3))≠1 by omega)
      rw [div] at eq
      have step : 2*b n (j+4*(k+1))=b n (j+4*k)+3*(j+4*k)+9 := by
        rw [show j+4*(k+1)=j+4*k+3+1 by omega]; omega
      have cast := congrArg (fun a : ℕ => (a:ZMod 3)) step
      push_cast at cast
      change 2*X (k+1) = X k+3*((j:ZMod 3)+4*(k:ZMod 3))+9 at cast
      have zero3 : (3:ZMod 3)=0 := by decide
      have nine : (9:ZMod 3)=0 := by decide
      have neg : (2:ZMod 3)= -1 := by decide
      rw [zero3,nine,neg] at cast
      rw [pow_succ]
      have ih' := ih (by omega)
      linear_combination -cast - ih'
  have no_common (a x : ℕ) (cop : Nat.gcd a x=1) :
      ¬ ((a:ZMod 3)=0 ∧ (x:ZMod 3)=0) := by
    rintro ⟨ha,hx⟩
    have dvd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp ha) ((ZMod.natCast_eq_zero_iff _ _).mp hx)
    omega
  have req (k : Fin 6) :
      ¬ ((t+4*(k.val:ZMod 3)+1)=0 ∧ (-1)^k.val * X 0=0) ∧
      ¬ ((t+4*(k.val:ZMod 3)+2)=0 ∧ (-1)^k.val * X 0+t+4*(k.val:ZMod 3)+1=0) := by
    obtain ⟨add,_⟩ := worst k k.isLt
    have f0 := add 0 (by decide)
    have f1 := add 1 (by decide)
    simp only [Nat.add_zero] at f0
    have a0 := no_common _ _ f0
    have a1 := no_common _ _ f1
    rw [b,if_pos f0] at a1
    push_cast at a0 a1
    have Xk := phase k k.isLt.le
    change (b n (j+4*k.val):ZMod 3)=_ at Xk
    rw [Xk] at a0 a1
    dsimp [t]
    constructor
    · rintro ⟨z,x⟩; apply a0; exact ⟨by linear_combination z,x⟩
    · rintro ⟨z,x⟩; apply a1; exact ⟨by linear_combination z,by linear_combination x⟩
  exact (show ∀ t x : ZMod 3, ¬ ∀ k : Fin 6,
      ¬ (t+4*(k.val:ZMod 3)+1=0 ∧ (-1)^k.val*x=0) ∧
      ¬ (t+4*(k.val:ZMod 3)+2=0 ∧ (-1)^k.val*x+t+4*(k.val:ZMod 3)+1=0) by decide) t (X 0) req

/-- An endpoint above 5t/2 requires the unique extreme block. -/
theorem extreme_only {n j q : ℕ} (strip : b n j≤3*(j+1)) (hq : q≤3)
    (adds : ∀ i<q, Nat.gcd (j+i+2) (b n (j+i))=1)
    (hd : Nat.gcd (j+q+2) (b n (j+q))≠1)
    (high : 5*(j+q+2)<2*b n (j+q+1)) :
    q=3 ∧ Nat.gcd (j+q+2) (b n (j+q))=2 := by
  have pre := addition_block n j q adds
  obtain ⟨two,eq⟩ := division_product hd
  have halves := (Nat.mul_le_mul_right (b n (j+q+1)) two).trans eq.le
  have qeq : q=3 := by interval_cases q <;> simp_all only [Nat.add_zero,Nat.reduceAdd,
    Nat.zero_mul,Nat.one_mul,Nat.mul_one,Nat.mul_zero,Nat.reduceMul] <;> omega
  refine ⟨qeq,?_⟩
  subst q
  by_contra! ne
  have three : 3≤Nat.gcd (j+3+2) (b n (j+3)) := by omega
  have bound := (Nat.mul_le_mul_right (b n (j+3+1)) three).trans eq.le
  omega

/-- From the sharp strip there is a division with endpoint at most 5t/2
within 24 updates, still in the sharp strip. -/
theorem recurrent_return (n j : ℕ) (_time : 4≤j+1) (strip : b n j+18≤3*(j+1)) :
    ∃ a≥j, a<j+24 ∧ Nat.gcd (a+2) (b n a)≠1 ∧ b n (a+1)+18≤3*(a+2) ∧
      2*b n (a+1)≤5*(a+2) := by
  by_contra absent
  have force (k : ℕ) (hk : k<6) (small : b n (j+4*k)+18≤3*(j+4*k+1)) :
      (∀ i<3, Nat.gcd (j+4*k+i+2) (b n (j+4*k+i))=1) ∧
      Nat.gcd (j+4*k+3+2) (b n (j+4*k+3))=2 ∧
      b n (j+4*(k+1))+18≤3*(j+4*(k+1)+1) := by
    let s := j+4*k
    obtain ⟨q,hq,adds,hd⟩ := first_division n s
    have half := block_halving (by dsimp [s]; omega : 4 ≤ s+1) hq adds hd
    change b n s+18≤3*(s+1) at small
    have near : b n (s+q+1)+18≤3*(s+q+2) := by omega
    have high : 5*(s+q+2)<2*b n (s+q+1) := by
      by_contra! low
      exact absent ⟨s+q,by dsimp [s]; omega,by dsimp [s]; omega,hd,near,low⟩
    obtain ⟨eq,d⟩ := extreme_only (by omega : b n s≤3*(s+1)) hq adds hd high
    subst q
    refine ⟨adds,d,?_⟩
    dsimp [s] at near
    rw [show j+4*(k+1)=j+4*k+3+1 by omega]
    exact near
  have small (k : ℕ) (hk : k≤6) : b n (j+4*k)+18≤3*(j+4*k+1) := by
    induction k with
    | zero => simpa using strip
    | succ k ih => exact (force k (by omega) (ih (by omega))).2.2
  apply no_six_worst n j
  intro k hk
  have v := force k hk (small k hk.le)
  exact ⟨v.1,v.2.1⟩

theorem main : H1 → H2 → OMA.R_oeis_a091508_R2.H2 := by
  intro escape comparison n j hn _ _ _
  obtain ⟨s,first,_,ts,initial⟩ := enter_strip n j
  obtain ⟨a,large,_,div,strip,half⟩ := recurrent_return n (s+1) ts initial
  have t : 4≤a+2 := by omega
  by_cases done : b n (a+1)≤a+2
  · exact ⟨a+1,by omega,done⟩
  have ev := escape n a hn div t (by omega) strip half
  have equiv := comparison n (a+1) t strip
  obtain ⟨k,lo,small⟩ := equiv.mp (by simpa only [Nat.add_assoc,Nat.reduceAdd] using ev)
  exact ⟨k,by omega,small⟩

end OMA.R_oeis_a091508_R2_H2_R1
