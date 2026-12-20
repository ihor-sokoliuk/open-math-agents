import OMAReductions.R_oeis_a214495_R1

-- Credit: @ihor-sokoliuk
/-!
For Q = 3^n write the even multiplier as 2(i+1), 0 ≤ i < (Q-1)/2.
Sieve out 2(i+1)Q = ±1 modulo primes from 5 to Q. The Chinese remainder
count handles all complete periods of each intersection, leaving only
the discrepancies on the last incomplete periods.
-/

namespace OMA.R_oeis_a214495_R1_H2_R1

open Finset

theorem period_count (f : ℕ → Prop) [DecidablePred f] (d N : ℕ)
    (hf : Function.Periodic f d) :
    ((range N).filter f).card = N / d * ((range d).filter f).card +
      ((range (N % d)).filter f).card := by
  have step (k : ℕ) : ((range (k+d)).filter f).card =
      ((range d).filter f).card + ((range k).filter f).card := by
    rw [add_comm k d]
    simp only [card_eq_sum_ones,sum_filter,sum_range_add]
    congr 1
    exact sum_congr rfl fun i _ => by simp only [add_comm d i,hf i]
  have rep (k r : ℕ) : ((range (r + d*k)).filter f).card =
      k * ((range d).filter f).card + ((range r).filter f).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← add_assoc,step,ih,Nat.succ_mul]
      omega
  simpa only [Nat.mod_add_div] using rep (N / d) (N % d)

/-- The sieve count, with each intersection represented by a predicate. -/
theorem sieve_count (P : Finset ℕ) (b : ℕ → ℕ → Prop) [∀ p, DecidablePred (b p)] (N : ℕ) :
    (((range N).filter fun i => ∀ p ∈ P, ¬ b p i).card : ℚ) =
      ∑ J ∈ P.powerset, (-1 : ℚ) ^ J.card *
        (((range N).filter fun i => ∀ p ∈ J, b p i).card : ℚ) := by
  let f := fun (i p : ℕ) => if b p i then (-1 : ℚ) else 0
  have left (i : ℕ) : (if ∀ p ∈ P, ¬ b p i then (1 : ℚ) else 0) =
      ∏ p ∈ P, (1 + f i p) := by
    split_ifs with h
    · exact (prod_eq_one (fun p hp => by simp [f,h p hp])).symm
    · push Not at h
      obtain ⟨p,hp,hb⟩ := h
      exact (prod_eq_zero hp (by simp [f,hb])).symm
  have right (J : Finset ℕ) (i : ℕ) :
      (-1 : ℚ) ^ J.card * (if ∀ p ∈ J, b p i then 1 else 0) =
        ∏ p ∈ J, f i p := by
    split_ifs with h
    · rw [mul_one, ← prod_const]
      exact prod_congr rfl fun p hp => by simp [f,h p hp]
    · push Not at h
      obtain ⟨p,hp,hb⟩ := h
      rw [mul_zero]
      exact (prod_eq_zero hp (by simp [f,hb])).symm
  simp_rw [← sum_boole, mul_sum, left, right, prod_one_add]
  rw [sum_comm]

theorem nonsmall (Q m v : ℕ) (hm : 0 < m) (hbound : 2*m < Q)
    (hv : v = 2*m*Q-1 ∨ v = 2*m*Q+1) :
    1 < v ∧ v < Q ^ 2 := by
  have low : 2 * Q ≤ 2*m*Q := Nat.mul_le_mul_right _ (by omega)
  have high : (2*m+1)*Q ≤ Q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hbound
  rw [add_mul,one_mul] at high
  omega

theorem prime_cutoff (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (hbound : 2*m < 3^n)
    (hgood : ∀ p ∈ (3^n : ℕ).primesLE, 5 ≤ p →
      ¬ ((m : ZMod p) * (2 * 3^n : ℕ) = 1 ∨ (m : ZMod p) * (2 * 3^n : ℕ) = -1)) :
    (2*m*3^n-1).Prime ∧ (2*m*3^n+1).Prime := by
  let Q : ℕ := 3^n
  have hQ : 3 ≤ Q := Nat.le_self_pow (by omega) _
  have hd3 : 3 ∣ Q := dvd_pow_self _ (by omega)
  have ha (v : ℕ) (hv : v = 2*m*Q-1 ∨ v = 2*m*Q+1) : v.Prime := by
    obtain ⟨hl,hh⟩ := nonsmall Q m v hm hbound hv
    by_contra hnp
    let p := v.minFac
    have hp : p.Prime := Nat.minFac_prime hl.ne'
    have hd : p ∣ v := Nat.minFac_dvd v
    have hpQ : p ≤ Q := by
      have hs : p ^ 2 < Q ^ 2 := (Nat.minFac_sq_le_self (by omega) hnp).trans_lt hh
      by_contra! h
      exact hs.not_ge (Nat.pow_le_pow_left h.le _)
    have he : (m : ZMod p) * (2 * Q : ℕ) = 1 ∨ (m : ZMod p) * (2 * Q : ℕ) = -1 := by
      have hz := (ZMod.natCast_eq_zero_iff v p).mpr hd
      have hx : (m : ZMod p) * (2 * Q : ℕ) = ((2*m*Q : ℕ) : ZMod p) := by push_cast; ring
      rw [hx]
      rcases hv with hv|hv
      · left
        have hpos : 0 < 2*m*Q := by positivity
        rw [show 2*m*Q = v+1 by omega, Nat.cast_add,hz,Nat.cast_one,zero_add]
      · right
        rw [hv,Nat.cast_add,Nat.cast_one] at hz
        exact eq_neg_of_add_eq_zero_left hz
    have hp5 : 5 ≤ p := by
      by_contra! hp5
      have hd' : p ∣ 2*Q := by
        have : p = 2 ∨ p = 3 := by
          have := hp.two_le
          have h4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
          omega
        rcases this with h|h
        · rw [h]; exact dvd_mul_right 2 Q
        · rw [h]; exact dvd_mul_of_dvd_right hd3 2
      have : Fact p.Prime := ⟨hp⟩
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd',mul_zero] at he
      simp at he
    exact hgood p (Nat.mem_primesLE.mpr ⟨hpQ,hp⟩) hp5 he
  exact ⟨ha _ (Or.inl rfl),ha _ (Or.inr rfl)⟩

theorem centered (N d B R : ℕ) (hd : 0 < d) :
    (((N / d * B + R : ℕ)) : ℚ) =
      (N : ℚ) * B / d + ((R : ℚ) - ((N % d : ℕ) : ℚ) * B / d) := by
  have he : ((N % d : ℕ) : ℚ) + d * ((N / d : ℕ) : ℚ) = N := by
    exact_mod_cast Nat.mod_add_div N d
  have hn : (d : ℚ) ≠ 0 := by positivity
  rw [Nat.cast_add,Nat.cast_mul]
  field_simp
  linear_combination (B : ℚ) * he

theorem discrepancy (P : Finset ℕ) (b : ℕ → ℕ → Prop) [∀ p, DecidablePred (b p)] (N : ℕ)
    (h : ∀ J ⊆ P, let d := ∏ p ∈ J, p
                   let f := fun i => ∀ p ∈ J, b p i
                   0 < d ∧ Function.Periodic f d ∧ ((range d).filter f).card = 2^J.card) :
    (((range N).filter fun i => ∀ p ∈ P, ¬ b p i).card : ℚ) =
      (N : ℚ) * (∏ p ∈ P, (1 - (2 : ℚ) / p)) +
        ∑ J ∈ P.powerset,
          let d := ∏ p ∈ J, p
          let f := fun i => ∀ p ∈ J, b p i
          (-1 : ℚ)^J.card * ((((range (N % d)).filter f).card : ℚ) -
            ((N % d : ℕ) : ℚ) * (2:ℚ)^J.card / d) := by
  have hmain : (N : ℚ) * (∏ p ∈ P, (1 - (2 : ℚ) / p)) =
      ∑ J ∈ P.powerset, (-1 : ℚ)^J.card * ((N : ℚ) * (2:ℚ)^J.card / (∏ p ∈ J, p : ℕ)) := by
    simp only [sub_eq_add_neg,prod_one_add,mul_sum]
    apply sum_congr rfl
    intro J _
    rw [prod_neg,prod_div_distrib,prod_const,Nat.cast_prod]
    ring
  rw [sieve_count,hmain,← sum_add_distrib]
  apply sum_congr rfl
  intro J hJ
  obtain ⟨hd,hper,hcnt⟩ := h J (mem_powerset.mp hJ)
  let d := ∏ p ∈ J, p
  let f := fun i => ∀ p ∈ J, b p i
  rw [period_count f d N hper,hcnt,centered _ _ _ _ hd]
  simp only [Nat.cast_pow,Nat.cast_ofNat,mul_add,d,f]

/-- Simultaneous forbidden classes in one complete period. -/
def H1 : Prop :=
  ∀ (A : ℕ) (J : Finset ℕ), (∀ p ∈ J, p.Prime ∧ 2 < p ∧ ¬ p ∣ A) →
    ((range (∏ p ∈ J, p)).filter fun i => ∀ p ∈ J,
      ((i : ZMod p) + 1) * A = 1 ∨ ((i : ZMod p) + 1) * A = -1).card = 2 ^ J.card

/-- One-sided cancellation among the final, incomplete periods. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n →
    let Q : ℕ := 3^n
    let N : ℕ := (Q-1)/2
    let P := (Q : ℕ).primesLE.filter fun p => 5 ≤ p
    0 < (N : ℚ) * (∏ p ∈ P, (1 - (2 : ℚ) / p)) +
      ∑ J ∈ P.powerset,
        let d := ∏ p ∈ J, p
        let f := fun i : ℕ => ∀ p ∈ J,
          ((i : ZMod p) + 1) * (2*Q : ℕ) = 1 ∨ ((i : ZMod p) + 1) * (2*Q : ℕ) = -1
        (-1 : ℚ)^J.card * ((((range (N % d)).filter f).card : ℚ) -
          ((N % d : ℕ) : ℚ) * (2:ℚ)^J.card / d)

theorem main : H1 → H2 → OMA.R_oeis_a214495_R1.H2 := by
  intro h1 h2 n hn hn0
  let Q : ℕ := 3^n
  let N : ℕ := (Q-1)/2
  let P := Q.primesLE.filter fun p => 5 ≤ p
  let b := fun (p i : ℕ) =>
    ((i : ZMod p) + 1) * (2*Q : ℕ) = 1 ∨ ((i : ZMod p) + 1) * (2*Q : ℕ) = -1
  have ok (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2 < p ∧ ¬ p ∣ 2*Q := by
    obtain ⟨hp,h5⟩ := mem_filter.mp hp
    have hpr := (Nat.mem_primesLE.mp hp).2
    refine ⟨hpr,by omega,?_⟩
    intro hd
    rcases hpr.dvd_mul.mp hd with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) (hpr.dvd_of_dvd_pow h)
      omega
  have h (J : Finset ℕ) (hj : J ⊆ P) :
      let d := ∏ p ∈ J, p
      let f := fun i => ∀ p ∈ J, b p i
      0 < d ∧ Function.Periodic f d ∧ ((range d).filter f).card = 2^J.card := by
    refine ⟨prod_pos (fun p hp => (ok p (hj hp)).1.pos),?_,h1 (2*Q) J (fun p hp => ok p (hj hp))⟩
    intro i
    apply propext
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    have hd := (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_prod_of_mem (fun p => p) hp)
    simp only [b,Nat.cast_add,hd,add_zero]
  have hpos : 0 < (((range N).filter fun i => ∀ p ∈ P, ¬ b p i).card : ℚ) := by
    rw [discrepancy P b N h]
    exact h2 n hn
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < ((range N).filter fun i => ∀ p ∈ P, ¬ b p i).card by
    exact_mod_cast hpos)
  obtain ⟨hi,hgood⟩ := mem_filter.mp hi
  have hle : 2*(i+1) < Q := by
    have hk : i < (Q-1)/2 := mem_range.mp hi
    omega
  refine ⟨Q-2*(i+1),by omega,?_⟩
  change ((Q-(Q-2*(i+1)))*Q-1).Prime ∧ ((Q-(Q-2*(i+1)))*Q+1).Prime
  rw [Nat.sub_sub_self hle.le]
  apply prime_cutoff n (i+1) hn0 (by omega) hle
  intro p hp h5
  simpa only [Nat.cast_add,Nat.cast_one,b,Q] using hgood p (mem_filter.mpr ⟨hp,h5⟩)

end OMA.R_oeis_a214495_R1_H2_R1
