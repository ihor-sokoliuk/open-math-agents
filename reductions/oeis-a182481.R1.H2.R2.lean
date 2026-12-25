import OMAReductions.R_oeis_a182481_R1
import Mathlib

/-!
# Signed discrepancies of the incomplete periods for the twin progression

Credit: @ihor-sokoliuk

On X < k ≤ 2X, sieve through the square root of 12Xn+1. For each
prime subset T remove all complete periods from the count failing every
test in T. H1 compares a signed sum of the remaining discrepancies to
the local product. H2 is an unconditional counting lemma for one period.
-/

open Finset

namespace OMA.R_oeis_a182481_R1_H2_R2

/-- One-sided cancellation of the signed errors on residual intervals.
All terms are scaled by the same positive integer Q. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ B : ℕ, ∃ X : ℕ, B < X ∧
    let S := (range (Nat.sqrt (12*X*n+1)+1)).filter Nat.Prime
    let Q := ∏ p ∈ S, p
    let w : ℕ → ℕ := fun p => if p ∣ 6*n then 0 else 2
    let bad := fun (p : ℕ) (a : ZMod p) =>
      ((6*n:ℕ) : ZMod p)*a = 1 ∨ ((6*n:ℕ) : ZMod p)*a = -1
    (∑ T ∈ S.powerset,
       let r := X % (∏ p ∈ T, p)
       let A := ((Ioc X (X+r)).filter (fun k => ∀ p ∈ T, bad p k)).card
       (-1:ℤ)^T.card * ((r:ℤ) * (∏ p ∈ S \ T, (p:ℤ)) * (∏ p ∈ T, (w p:ℤ)) -
         (Q:ℤ) * (A:ℤ))) <
      (X:ℤ) * ∏ p ∈ S, ((p:ℤ) - (w p:ℤ))

/-- Arbitrary local tests on distinct prime moduli count multiplicatively
on any interval of length the product, including the empty product. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
    ∀ (P : ∀ p : ℕ, ZMod p → Prop) [∀ p, DecidablePred (P p)] (b : ℕ),
    ((Ioc b (b + ∏ p ∈ S, p)).filter (fun k => ∀ p ∈ S, P p k)).card =
      ∏ p ∈ S, ((range p).filter (fun a : ℕ => P p a)).card

/-- The bad residues are empty or a pair. Multiplication by 6n
sends them bijectively to 1 and -1 in the latter case. -/
lemma local_bad (n p : ℕ) (hp : Nat.Prime p) :
    ((range p).filter (fun a : ℕ =>
      ((6*n:ℕ) : ZMod p)*a = 1 ∨ ((6*n:ℕ) : ZMod p)*a = -1)).card =
      if p ∣ 6*n then 0 else 2 := by
  let : Fact p.Prime := ⟨hp⟩
  let c := ((6*n:ℕ) : ZMod p)
  by_cases hd : p ∣ 6*n
  · simp [(ZMod.natCast_eq_zero_iff _ _).mpr hd,hd]
  rw [if_neg hd]
  have hc : c ≠ 0 := fun h => hd ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hne : (1:ZMod p) ≠ -1 := by
    intro e
    have h0 : ((2:ℕ) : ZMod p) = 0 := by
      simpa only [Nat.cast_ofNat,one_add_one_eq_two] using eq_neg_iff_add_eq_zero.mp e
    exact hd (((ZMod.natCast_eq_zero_iff _ _).mp h0).trans
      (dvd_mul_of_dvd_left (by decide : 2 ∣ 6) n))
  rw [← card_pair hne]
  refine card_bij (fun a _ => c * a) ?_ ?_ ?_
  · intro a ha
    simpa only [mem_insert,mem_singleton,c] using (mem_filter.mp ha).2
  · intro a ha b hb e
    have he := (ZMod.natCast_eq_natCast_iff' a b p).mp (mul_left_cancel₀ hc e)
    rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)] at he
  · intro z hz
    have eq : c * ((c⁻¹ * z).val : ZMod p) = z := by
      rw [ZMod.natCast_zmod_val, mul_inv_cancel_left₀ hc]
    refine ⟨(c⁻¹ * z).val,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),?_⟩,eq⟩
    change c * ((c⁻¹ * z).val : ZMod p) = 1 ∨ c * ((c⁻¹ * z).val : ZMod p) = -1
    rw [eq]
    simpa using hz

lemma local_good (n p : ℕ) (hp : Nat.Prime p) :
    ((range p).filter (fun a : ℕ =>
      ¬ (((6*n:ℕ) : ZMod p)*a = 1 ∨ ((6*n:ℕ) : ZMod p)*a = -1))).card =
      p - (if p ∣ 6*n then 0 else 2) := by
  have h := card_filter_add_card_filter_not (s:=range p)
    (fun a : ℕ => ((6*n:ℕ) : ZMod p)*a = 1 ∨ ((6*n:ℕ) : ZMod p)*a = -1)
  rw [local_bad n p hp, card_range] at h
  omega

lemma sieve_criterion {a M : ℕ} (h : 2 ≤ a) (ha : a ≤ M) (ht : Nat.sqrt M < a) :
    Nat.Prime a ↔ ∀ p ∈ (range (Nat.sqrt M + 1)).filter Nat.Prime, ¬p ∣ a := by
  constructor
  · intro pr p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact (Nat.prime_def_lt'.mp pr).2 p h2.two_le
      (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp h1)) ht)
  · intro hh
    by_contra he
    have hm := Nat.minFac_sq_le_self (by omega : 0 < a) he
    exact hh a.minFac (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_sqrt'.mpr (hm.trans ha))), Nat.minFac_prime (by omega)⟩) (Nat.minFac_dvd _)

lemma window {X n k : ℕ} (hn : 0 < n) (hk : k ∈ Ioc X (2*X)) :
    ((6*k*n-1).Prime ∧ (6*k*n+1).Prime) ↔
      ∀ p ∈ (range (Nat.sqrt (12*X*n+1)+1)).filter Nat.Prime,
        ¬ (((6*n:ℕ) : ZMod p)*k = 1 ∨ ((6*n:ℕ) : ZMod p)*k = -1) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hk
  have hmin : 6 ≤ 6*k*n := by
    simpa using Nat.mul_le_mul (show 6 ≤ 6*k by omega) hn
  have hmax : 6*k*n ≤ 12*X*n := Nat.mul_le_mul_right n (by omega)
  have hle : 12*X*n ≤ 2*(6*k*n) := by
    rw [← mul_assoc 2]
    exact Nat.mul_le_mul_right n (by omega)
  have ht : Nat.sqrt (12*X*n+1) < 6*k*n-1 := by
    apply Nat.sqrt_lt.mpr
    have e : 6*k*n-1+1 = 6*k*n := by omega
    nlinarith [show 5 ≤ 6*k*n-1 by omega]
  rw [sieve_criterion (M:=12*X*n+1) (by omega) (by omega) ht,
    sieve_criterion (M:=12*X*n+1) (a:=6*k*n+1) (by omega) (by omega) (by omega),
    ← forall_and]
  refine forall_congr' fun p => ?_
  rw [← forall_and]
  refine forall_congr' fun _ => ?_
  have e : ((6*k*n:ℕ):ZMod p) = ((6*n:ℕ) : ZMod p)*k := by
    rw [show 6*k*n = 6*n*k by ring, Nat.cast_mul]
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub (show 1 ≤ 6*k*n by omega),Nat.cast_add,Nat.cast_one,e,
      sub_eq_zero,← eq_neg_iff_add_eq_zero,not_or]

lemma remove_periods (P : ℕ → Prop) [DecidablePred P] (b L q c : ℕ)
    (h : ∀ a, ((Ioc a (a+q)).filter P).card = c) :
    ((Ioc b (b+L)).filter P).card =
      ((Ioc b (b+L%q)).filter P).card + (L/q)*c := by
  have aux (d : ℕ) : ((Ioc b (b+L%q+d*q)).filter P).card =
      ((Ioc b (b+L%q)).filter P).card + d*c := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.succ_mul, ← add_assoc, ← Ioc_union_Ioc_eq_Ioc
        (show b ≤ b+L%q+d*q by omega) (by omega), filter_union,
        card_union_of_disjoint (disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)),
        ih,h,Nat.succ_mul, add_assoc]
  have eq : b + L%q + (L/q)*q = b + L := by
    rw [add_assoc,mul_comm (L/q), Nat.mod_add_div]
  simpa only [eq] using aux (L/q)

lemma sieve_count (I S : Finset ℕ) (P : ℕ → ℕ → Prop) [∀ p, DecidablePred (P p)] :
    (((I.filter fun k => ∀ p ∈ S, ¬P p k).card) : ℤ) =
      ∑ T ∈ S.powerset, (-1:ℤ)^T.card * ((I.filter fun k => ∀ p ∈ T, P p k).card:ℤ) := by
  have ind (k : ℕ) : (if ∀ p ∈ S, ¬P p k then (1:ℤ) else 0) =
      ∑ T ∈ S.powerset, (-1:ℤ)^T.card * (if ∀ p ∈ T, P p k then 1 else 0) := by
    let g := fun p => if P p k then (1:ℤ) else 0
    have hg (T : Finset ℕ) : (∏ p ∈ T, g p) = if ∀ p ∈ T, P p k then 1 else 0 := by
      split
      · rename_i h
        exact prod_eq_one fun p hp => if_pos (h p hp)
      · rename_i h
        push Not at h
        obtain ⟨p,hp,hn⟩ := h
        exact prod_eq_zero hp (if_neg hn)
    have ht := Finset.prod_sub (fun _ => (1:ℤ)) g S
    simp only [prod_const_one,mul_one,hg] at ht
    rw [← ht]
    split
    · rename_i h
      exact (prod_eq_one fun p hp => by simp [g,h p hp]).symm
    · rename_i h
      push Not at h
      obtain ⟨p,hp,hy⟩ := h
      exact (prod_eq_zero hp (by simp [g,hy])).symm
  have hh := sum_congr (s₁:=I) rfl (fun k _ => ind k)
  rw [sum_comm] at hh
  simp only [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh

/-- The residual discrepancy equals the full discrepancy after scaling.
This includes q = 1, where the remainder is zero. -/
lemma residual (P : ℕ → Prop) [DecidablePred P] (X q c D Q : ℕ)
    (hq : D*q = Q) (h : ∀ a, ((Ioc a (a+q)).filter P).card = c) :
    ((X%q : ℕ):ℤ) * D * c - (Q:ℤ)*((Ioc X (X+X%q)).filter P).card =
      (X:ℤ)*D*c - (Q:ℤ)*((Ioc X (2*X)).filter P).card := by
  rw [two_mul, remove_periods P X X q c h,← hq]
  have he : ((X%q:ℕ):ℤ) + (q:ℤ)*((X/q:ℕ):ℤ) = (X:ℤ) := by
    exact_mod_cast Nat.mod_add_div X q
  simp only [Nat.cast_add,Nat.cast_mul]
  linear_combination (D:ℤ)*c*he

/-- Signed error = main term minus the scaled survivor count. -/
lemma discrepancy (crt : H2) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p)
    (P : ∀ p : ℕ, ZMod p → Prop) [∀ p, DecidablePred (P p)]
    (w : ℕ → ℕ) (hw : ∀ p ∈ S, ((range p).filter (fun a : ℕ => P p a)).card = w p)
    (X : ℕ) :
    let Q := ∏ p ∈ S, p
    (∑ T ∈ S.powerset,
       let r := X % (∏ p ∈ T, p)
       let A := ((Ioc X (X+r)).filter (fun k => ∀ p ∈ T, P p k)).card
       (-1:ℤ)^T.card * ((r:ℤ) * (∏ p ∈ S \ T, (p:ℤ)) * (∏ p ∈ T, (w p:ℤ)) -
         (Q:ℤ) * (A:ℤ))) =
      (X:ℤ) * (∏ p ∈ S, ((p:ℤ) - (w p:ℤ))) -
      (Q:ℤ) * ((Ioc X (2*X)).filter (fun k => ∀ p ∈ S, ¬P p k)).card := by
  intro Q
  rw [sieve_count (Ioc X (2*X)) S (fun p k => P p k),
      Finset.prod_sub (fun p : ℕ => (p:ℤ)) (fun p => (w p:ℤ)),mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun T hT => ?_
  have ht := mem_powerset.mp hT
  have h (a : ℕ) : ((Ioc a (a+∏ p ∈ T,p)).filter (fun k => ∀ p ∈ T, P p k)).card =
      ∏ p ∈ T, w p := by
    rw [crt T (fun p hp => hs p (ht hp)) P a]
    exact prod_congr rfl fun p hp => hw p (ht hp)
  have he := residual (fun k => ∀ p ∈ T, P p k) X (∏ p ∈ T,p) (∏ p ∈ T,w p)
    (∏ p ∈ S \ T,p) Q (prod_sdiff ht) h
  simp only [Nat.cast_prod] at he
  dsimp only
  rw [he]
  ring

lemma full_period_good (crt : H2) (n b : ℕ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p) :
    ((Ioc b (b + ∏ p ∈ S, p)).filter (fun k => ∀ p ∈ S,
      ¬ (((6*n:ℕ) : ZMod p)*k = 1 ∨ ((6*n:ℕ) : ZMod p)*k = -1))).card =
      ∏ p ∈ S, (p - (if p ∣ 6*n then 0 else 2)) := by
  rw [crt S hs (fun p a => ¬ (((6*n:ℕ) : ZMod p)*a = 1 ∨ ((6*n:ℕ) : ZMod p)*a = -1)) b]
  exact prod_congr rfl fun p hp => local_good n p (hs p hp)

lemma main_term_pos (n X : ℕ) (hX : 0 < X) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p) :
    0 < (X:ℤ) * ∏ p ∈ S, ((p:ℤ) - ((if p ∣ 6*n then 0 else 2 : ℕ):ℤ)) := by
  apply mul_pos (by positivity)
  refine prod_pos fun p hp => ?_
  have hl := (hs p hp).two_le
  split
  · omega
  · rename_i h
    have : p ≠ 2 := fun e => h (e.symm ▸ dvd_mul_of_dvd_left (by decide : 2 ∣ 6) n)
    omega

lemma test_iff (crt : H2) (n X : ℕ) (hn : 0 < n) :
    (
    let S := (range (Nat.sqrt (12*X*n+1)+1)).filter Nat.Prime
    let Q := ∏ p ∈ S, p
    let w : ℕ → ℕ := fun p => if p ∣ 6*n then 0 else 2
    let bad := fun (p : ℕ) (a : ZMod p) =>
      ((6*n:ℕ) : ZMod p)*a = 1 ∨ ((6*n:ℕ) : ZMod p)*a = -1
    (∑ T ∈ S.powerset,
       let r := X % (∏ p ∈ T, p)
       let A := ((Ioc X (X+r)).filter (fun k => ∀ p ∈ T, bad p k)).card
       (-1:ℤ)^T.card * ((r:ℤ) * (∏ p ∈ S \ T, (p:ℤ)) * (∏ p ∈ T, (w p:ℤ)) -
         (Q:ℤ) * (A:ℤ))) <
      (X:ℤ) * ∏ p ∈ S, ((p:ℤ) - (w p:ℤ))) ↔
      ∃ k ∈ Ioc X (2*X), (6*k*n-1).Prime ∧ (6*k*n+1).Prime := by
  let S := (range (Nat.sqrt (12*X*n+1)+1)).filter Nat.Prime
  let bad := fun (p : ℕ) (a : ZMod p) =>
    ((6*n:ℕ) : ZMod p)*a = 1 ∨ ((6*n:ℕ) : ZMod p)*a = -1
  let w := fun p : ℕ => if p ∣ 6*n then 0 else 2
  have hs : ∀ p ∈ S, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
  have hw : ∀ p ∈ S, ((range p).filter (fun a : ℕ => bad p a)).card = w p :=
    fun p hp => local_bad n p (hs p hp)
  have hq : (0:ℤ) < ((∏ p ∈ S, p:ℕ):ℤ) := by
    exact_mod_cast prod_pos (fun p hp => (hs p hp).pos)
  have he := discrepancy crt S hs bad w hw X
  dsimp only at he ⊢
  rw [he,sub_lt_self_iff,mul_pos_iff_of_pos_left hq,Nat.cast_pos,card_pos]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨hi,hg⟩ := mem_filter.mp hk
    exact ⟨k,hi,(window hn hi).mpr hg⟩
  · rintro ⟨k,hi,hp⟩
    exact ⟨k,mem_filter.mpr ⟨hi,(window hn hi).mp hp⟩⟩

/-- Applying the tail to a multiple of n puts a witness precisely at the
right endpoint 2X of a window with X above any requested lower bound. -/
lemma large_windows (h : OMA.R_oeis_a182481_R1.H2) (n : ℕ) (hn : 0 < n) (B : ℕ) :
    ∃ X : ℕ, B < X ∧ (6*(2*X)*n-1).Prime ∧ (6*(2*X)*n+1).Prime := by
  have hb : 1000 < 2*(B+1001)*n := by
    have := Nat.mul_le_mul_left (2*(B+1001)) hn
    omega
  obtain ⟨k,hk,hm,hp⟩ := h _ (by omega : 0 < 2*(B+1001)*n) hb
  have eq : 6*k*(2*(B+1001)*n) = 6*(2*(k*(B+1001)))*n := by ring
  rw [eq] at hm hp
  have := Nat.mul_le_mul_right (B+1001) hk
  exact ⟨k*(B+1001),by omega,hm,hp⟩

lemma equivalence (crt : H2) : H1 ↔ OMA.R_oeis_a182481_R1.H2 := by
  constructor
  · intro h n hn _
    obtain ⟨X,hX,he⟩ := h n hn 0
    obtain ⟨k,hk,hp⟩ := (test_iff crt n X hn).mp he
    exact ⟨k,hX.trans (mem_Ioc.mp hk).1,hp⟩
  · intro h n hn B
    obtain ⟨X,hX,hp⟩ := large_windows h n hn B
    exact ⟨X,hX,(test_iff crt n X hn).mpr ⟨2*X,mem_Ioc.mpr ⟨by omega,le_rfl⟩,hp⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a182481_R1.H2 :=
  fun h crt => (equivalence crt).mp h

end OMA.R_oeis_a182481_R1_H2_R2

