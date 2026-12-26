import OMAReductions.R_wp_are_there_infinitely_many_prime_quadruplets_R1
import Mathlib

/-!
# Signed endpoint remainders for prime quadruplets

Credit: @ihor-sokoliuk
The mod-30 progression and moving sieve are due to @Oceanswave.
Source: https://github.com/lefttosolve2/open-math-agents/pull/173986

On [X,2X) take the full sieve up to the square root of 60X+19.
The reflection k ↦ −1−k interchanges the four factors in two pairs
up to sign. This gives a signed endpoint formula on the CRT roots.
-/

open Finset

namespace OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1_H2_R3

/-- A one-sided bound for the signed sum of residue errors.
The inner roots are all taken modulo d, independently of X. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ X : ℕ, B < X ∧
    let S := (range (Nat.sqrt (60*X+19)+1)).filter fun p => p.Prime ∧ 7 ≤ p
    let F := fun k : ℕ => (30*k+11)*(30*k+13)*(30*k+17)*(30*k+19)
    (∑ T ∈ S.powerset,
       let d := ∏ p ∈ T, p
       (-1:ℤ)^T.card * (∏ p ∈ S \ T, (p:ℤ)) *
         ∑ r ∈ (range d).filter (fun r => d ∣ F r),
           ((((2*X+r)%d : ℕ) : ℤ) - (((X+r)%d : ℕ) : ℤ))) <
      (X:ℤ) * ∏ p ∈ S, ((p:ℤ) - 4)

/-- Complete periods of prime congruence tests and a floor formula for
any test invariant under the reflection k ↦ −1−k modulo d. -/
def H2 : Prop :=
  (∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
    ∀ (P : ℕ → ℕ → Prop) [∀ p, DecidablePred (P p)],
    (∀ p ∈ S, ∀ k, P p (k % p) ↔ P p k) →
    ((range (∏ p ∈ S, p)).filter (fun k => ∀ p ∈ S, P p k)).card =
      ∏ p ∈ S, ((range p).filter (P p)).card) ∧
  (∀ (d : ℕ), 0 < d → ∀ (P : ℕ → Prop) [DecidablePred P],
    (∀ k r, d ∣ k+r+1 → (P k ↔ P r)) →
    ∀ N, ((range N).filter P).card = ∑ r ∈ (range d).filter P, (N+r)/d)

/-- The four affine forms give four distinct roots, including at p=7. -/
lemma four_roots (p : ℕ) (hp : Nat.Prime p) (h7 : 7 ≤ p) :
    ((range p).filter fun k => p ∣ (30*k+11)*(30*k+13)*(30*k+17)*(30*k+19)).card = 4 := by
  let : Fact p.Prime := ⟨hp⟩
  have h30 : ¬p ∣ 30 := by
    change ¬p ∣ 6 * 5
    exact hp.not_dvd_mul (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
      (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
  have hc : (-(30:ZMod p)) ≠ 0 := by
    rw [neg_ne_zero]
    simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 30 p).mp h30
  have distinct (a b : ℕ) (hab : a < b) (h : b-a ≤ 6 ∨ b-a = 8) :
      (a : ZMod p) ≠ b := by
    intro he
    have hd := (Nat.modEq_iff_dvd' hab.le).mp ((ZMod.natCast_eq_natCast_iff' a b p).mp he)
    rcases h with h|h
    · have := Nat.le_of_dvd (by omega) hd
      omega
    · rw [h] at hd
      have hh := hp.dvd_of_dvd_pow (show p ∣ 2^3 from hd)
      have := Nat.le_of_dvd (by decide) hh
      omega
  let A : Finset (ZMod p) := {11,13,17,19}
  have hA : A.card = 4 := by
    have a := distinct 11 13 (by decide) (by decide)
    have b := distinct 11 17 (by decide) (by decide)
    have c := distinct 11 19 (by decide) (by decide)
    have d := distinct 13 17 (by decide) (by decide)
    have e := distinct 13 19 (by decide) (by decide)
    have f := distinct 17 19 (by decide) (by decide)
    push_cast at a b c d e f
    simp [A,a,b,c,d,e,f]
  have root (k : ℕ) : p ∣ (30*k+11)*(30*k+13)*(30*k+17)*(30*k+19) ↔
      -(30:ZMod p) * k ∈ A := by
    have test (b : ℕ) : p ∣ 30*k+b ↔ -(30:ZMod p) * k = b := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,neg_mul,
        neg_eq_iff_add_eq_zero]
    simp only [hp.dvd_mul,test,A,mem_insert,mem_singleton,Nat.cast_ofNat,or_assoc]
  rw [← hA]
  refine card_bij (fun k _ => -(30:ZMod p) * k) ?_ ?_ ?_
  · exact fun k hk => (root k).mp (mem_filter.mp hk).2
  · intro a ha b hb he
    have e := (ZMod.natCast_eq_natCast_iff' a b p).mp (mul_left_cancel₀ hc he)
    rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)] at e
  · intro z hz
    let k := ((-(30:ZMod p))⁻¹ * z).val
    have eq : -(30:ZMod p) * k = z := by
      unfold k
      rw [ZMod.natCast_zmod_val,mul_inv_cancel_left₀ hc]
    exact ⟨k,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),
      (root k).mpr (eq.symm ▸ hz)⟩,eq⟩

lemma periodic (p k : ℕ) :
    let F := fun k : ℕ => (30*k+11)*(30*k+13)*(30*k+17)*(30*k+19)
    p ∣ F (k%p) ↔ p ∣ F k := by
  intro F
  have e : ((k%p:ℕ) : ZMod p) = k := by rw [ZMod.natCast_eq_natCast_iff',Nat.mod_mod]
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
  simp only [F,Nat.cast_mul,Nat.cast_add,e]

lemma reflect (d k r : ℕ) (hd : d ∣ k+r+1) :
    let F := fun k : ℕ => (30*k+11)*(30*k+13)*(30*k+17)*(30*k+19)
    d ∣ F k ↔ d ∣ F r := by
  intro F
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at he
  have e : (k : ZMod d) = -(r:ZMod d)-1 := by linear_combination he
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
  have hF : (F k : ZMod d) = F r := by
    unfold F
    push_cast
    rw [e]
    ring
  rw [hF]

lemma roots (crt : H2) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ 7 ≤ p) :
    let F := fun k : ℕ => (30*k+11)*(30*k+13)*(30*k+17)*(30*k+19)
    let d := ∏ p ∈ S, p
    ((range d).filter fun r => d ∣ F r).card = 4 ^ S.card := by
  intro F d
  have he (r : ℕ) : d ∣ F r ↔ ∀ p ∈ S, p ∣ F r :=
    ⟨fun h p hp => (dvd_prod_of_mem (fun x => x) hp).trans h,
      fun h => prod_primes_dvd _ (fun p hp => (hs p hp).1.prime) h⟩
  simp_rw [he]
  unfold d
  rw [crt.1 S (fun p hp => (hs p hp).1) (fun p k => p ∣ F k) (fun p _ => periodic p)]
  exact (prod_congr rfl (g:=fun _ => 4) (fun p hp => four_roots p (hs p hp).1 (hs p hp).2)).trans
    (prod_const _)

lemma full_period (crt : H2) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ 7 ≤ p) :
    let F := fun k : ℕ => (30*k+11)*(30*k+13)*(30*k+17)*(30*k+19)
    ((range (∏ p ∈ S,p)).filter fun k => ∀ p ∈ S, ¬p ∣ F k).card =
      ∏ p ∈ S, (p - 4) := by
  intro F
  rw [crt.1 S (fun p hp => (hs p hp).1) (fun p k => ¬p ∣ F k)
    (fun p _ k => not_congr (periodic p k))]
  refine prod_congr rfl fun p hp => ?_
  have h := card_filter_add_card_filter_not (s:=range p) (fun k => p ∣ F k)
  have hr : ((range p).filter (fun k => p ∣ F k)).card = 4 :=
    four_roots p (hs p hp).1 (hs p hp).2
  rw [hr, card_range] at h
  omega

-- Credit: @ihor-sokoliuk
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/359649
-- The finite inclusion-exclusion calculation is from reductions/oeis-a182481.R1.H2.R2.lean.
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


/-- A complete floor term for each forbidden root leaves only its
two signed endpoint residues. -/
lemma endpoint_error (crt : H2) (d : ℕ) (hd : 0 < d) (P : ℕ → Prop) [DecidablePred P]
    (href : ∀ k r, d ∣ k+r+1 → (P k ↔ P r)) (X : ℕ) :
    let B := (range d).filter P
    (∑ r ∈ B, ((((2*X+r)%d : ℕ) : ℤ) - (((X+r)%d : ℕ) : ℤ))) =
      (X:ℤ)*B.card - (d:ℤ)*((Ico X (2*X)).filter P).card := by
  intro B
  have h (N : ℕ) : (∑ r ∈ B, (((N+r)%d : ℕ) : ℤ)) =
      (N:ℤ)*B.card + (∑ r ∈ B, (r:ℤ)) - (d:ℤ)*((range N).filter P).card := by
    rw [crt.2 d hd P href N,Nat.cast_sum,mul_sum]
    rw [show (N:ℤ)*B.card = ∑ _ ∈ B, (N:ℤ) by simp [mul_comm],
      ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [eq_sub_iff_add_eq]
    exact_mod_cast Nat.mod_add_div (N+r) d
  have he : ((range (2*X)).filter P).card = ((range X).filter P).card +
      ((Ico X (2*X)).filter P).card := by
    rw [← Nat.Ico_zero_eq_range, ← Ico_union_Ico_eq_Ico (show 0 ≤ X by omega)
      (show X ≤ 2*X by omega), filter_union, Nat.Ico_zero_eq_range]
    exact card_union_of_disjoint (disjoint_filter_filter
      (disjoint_left.mpr (fun _ hi hj => (mem_range.mp hi).not_ge (mem_Ico.mp hj).1)))
  rw [sum_sub_distrib,h,h,he]
  push_cast
  ring

lemma discrepancy (crt : H2) (X : ℕ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ 7 ≤ p) :
    let F := fun k : ℕ => (30*k+11)*(30*k+13)*(30*k+17)*(30*k+19)
    let Q := ∏ p ∈ S, p
    (∑ T ∈ S.powerset,
       let d := ∏ p ∈ T, p
       (-1:ℤ)^T.card * (∏ p ∈ S \ T, (p:ℤ)) *
         ∑ r ∈ (range d).filter (fun r => d ∣ F r),
           ((((2*X+r)%d : ℕ) : ℤ) - (((X+r)%d : ℕ) : ℤ))) =
      (X:ℤ) * (∏ p ∈ S, ((p:ℤ) - 4)) -
      (Q:ℤ) * ((Ico X (2*X)).filter (fun k => ∀ p ∈ S, ¬p ∣ F k)).card := by
  intro F Q
  rw [sieve_count (Ico X (2*X)) S (fun p k => p ∣ F k),
    Finset.prod_sub (fun p : ℕ => (p:ℤ)) (fun _ => (4:ℤ)),mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun T hT => ?_
  have ht := mem_powerset.mp hT
  let d := ∏ p ∈ T, p
  have hd : 0 < d := prod_pos (fun p hp => (hs p (ht hp)).1.pos)
  have he (k : ℕ) : (∀ p ∈ T, p ∣ F k) ↔ d ∣ F k :=
    ⟨fun h => prod_primes_dvd _ (fun p hp => (hs p (ht hp)).1.prime) h,
      fun h p hp => (dvd_prod_of_mem (fun x => x) hp).trans h⟩
  have hr : ((range d).filter (fun r => d ∣ F r)).card = 4 ^ T.card :=
    roots crt T (fun p hp => hs p (ht hp))
  have hq : (Q : ℤ) = (∏ p ∈ S \ T, (p:ℤ)) * (d:ℤ) := by
    rw [← Nat.cast_prod, ← Nat.cast_mul]
    exact congrArg Nat.cast (prod_sdiff ht).symm
  have h := endpoint_error crt d hd (fun k => d ∣ F k) (reflect d) X
  dsimp only at h ⊢
  rw [hr] at h
  simp_rw [he]
  rw [h,hq,prod_const]
  push_cast
  ring

lemma point (k : ℕ) :
    (∀ q : ℕ, q.Prime → 7 ≤ q → q ^ 2 ≤ 30 * k + 19 →
      ¬ q ∣ (30 * k + 11) ∧ ¬ q ∣ (30 * k + 13) ∧ ¬ q ∣ (30 * k + 17) ∧ ¬ q ∣ (30 * k + 19)) ↔
    (30*k+11).Prime ∧ (30*k+13).Prime ∧ (30*k+17).Prime ∧ (30*k+19).Prime := by
  constructor
  · intro h
    have prime (a : ℕ) (hl : 11 ≤ a) (hu : a ≤ 19)
        (small : ∀ q : ℕ, q.Prime → q < 7 → ¬q ∣ 30*k+a)
        (large : ∀ q : ℕ, q.Prime → 7 ≤ q → q^2 ≤ 30*k+19 → ¬q ∣ 30*k+a) :
        (30*k+a).Prime := by
      by_contra he
      have hp := Nat.minFac_prime (show 30*k+a ≠ 1 by omega)
      have hd := Nat.minFac_dvd (30*k+a)
      rcases lt_or_ge (30*k+a).minFac 7 with hq | hq
      · exact small _ hp hq hd
      exact large _ hp hq ((Nat.minFac_sq_le_self (by omega) he).trans (by omega)) hd
    have ht (q : ℕ) (hp : q.Prime) (h7 : q < 7) :
        ¬q ∣ 30*k+11 ∧ ¬q ∣ 30*k+13 ∧ ¬q ∣ 30*k+17 ∧ ¬q ∣ 30*k+19 := by
      interval_cases q <;> norm_num at hp <;> omega
    exact ⟨prime 11 (by decide) (by decide) (fun q hp hq => (ht q hp hq).1)
        (fun q hp hq he => (h q hp hq he).1),
      prime 13 (by decide) (by decide) (fun q hp hq => (ht q hp hq).2.1)
        (fun q hp hq he => (h q hp hq he).2.1),
      prime 17 (by decide) (by decide) (fun q hp hq => (ht q hp hq).2.2.1)
        (fun q hp hq he => (h q hp hq he).2.2.1),
      prime 19 (by decide) (by decide) (fun q hp hq => (ht q hp hq).2.2.2)
        (fun q hp hq he => (h q hp hq he).2.2.2)⟩
  · rintro ⟨h1,h2,h3,h4⟩ q hq h7 hu
    have hl : q < 30*k+11 := by nlinarith
    have test (a : ℕ) (ha : (30*k+a).Prime) (h : 11 ≤ a) : ¬q ∣ 30*k+a :=
      (Nat.prime_def_lt'.mp ha).2 q hq.two_le (by omega)
    exact ⟨test 11 h1 le_rfl,test 13 h2 (by decide),test 17 h3 (by decide),test 19 h4 (by decide)⟩

/-- Even the left endpoint's smallest form exceeds the common cutoff.
Thus no genuine prime quadruplet is lost in the common sieve. -/
lemma window (X k : ℕ) (hk : k ∈ Ico X (2*X)) :
    let S := (range (Nat.sqrt (60*X+19)+1)).filter fun p => p.Prime ∧ 7 ≤ p
    (∀ p ∈ S, ¬p ∣ (30*k+11)*(30*k+13)*(30*k+17)*(30*k+19)) ↔
    ∀ q : ℕ, q.Prime → 7 ≤ q → q ^ 2 ≤ 30 * k + 19 →
      ¬ q ∣ (30 * k + 11) ∧ ¬ q ∣ (30 * k + 13) ∧ ¬ q ∣ (30 * k + 17) ∧ ¬ q ∣ (30 * k + 19) := by
  intro S
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  constructor
  · intro h q hq h7 he
    have ht : q ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_sqrt'.mpr (he.trans (by omega)))), hq,h7⟩
    simpa only [hq.dvd_mul,not_or,and_assoc] using h q ht
  · intro h q hq
    obtain ⟨hs,hp,_⟩ := mem_filter.mp hq
    have hsq := Nat.le_sqrt'.mp (Nat.le_of_lt_succ (mem_range.mp hs))
    have he : q < 30*k+11 := by nlinarith
    obtain ⟨h1,h2,h3,h4⟩ := (point k).mp h
    have test (a : ℕ) (ha : (30*k+a).Prime) (h : 11 ≤ a) : ¬q ∣ 30*k+a :=
      (Nat.prime_def_lt'.mp ha).2 q hp.two_le (by omega)
    simp only [hp.dvd_mul,not_or]
    exact ⟨⟨⟨test 11 h1 le_rfl,test 13 h2 (by decide)⟩,test 17 h3 (by decide)⟩,
      test 19 h4 (by decide)⟩

lemma block_iff (crt : H2) (X : ℕ) :
    (
    let S := (range (Nat.sqrt (60*X+19)+1)).filter fun p => p.Prime ∧ 7 ≤ p
    let F := fun k : ℕ => (30*k+11)*(30*k+13)*(30*k+17)*(30*k+19)
    (∑ T ∈ S.powerset,
       let d := ∏ p ∈ T, p
       (-1:ℤ)^T.card * (∏ p ∈ S \ T, (p:ℤ)) *
         ∑ r ∈ (range d).filter (fun r => d ∣ F r),
           ((((2*X+r)%d : ℕ) : ℤ) - (((X+r)%d : ℕ) : ℤ))) <
      (X:ℤ) * ∏ p ∈ S, ((p:ℤ) - 4)) ↔
    ∃ k ∈ Ico X (2*X), ∀ q : ℕ, q.Prime → 7 ≤ q → q ^ 2 ≤ 30 * k + 19 →
      ¬ q ∣ (30 * k + 11) ∧ ¬ q ∣ (30 * k + 13) ∧ ¬ q ∣ (30 * k + 17) ∧ ¬ q ∣ (30 * k + 19) := by
  let S := (range (Nat.sqrt (60*X+19)+1)).filter fun p => p.Prime ∧ 7 ≤ p
  have hs : ∀ p ∈ S, Nat.Prime p ∧ 7 ≤ p := fun p hp => (mem_filter.mp hp).2
  have hq : (0:ℤ) < ((∏ p ∈ S, p:ℕ):ℤ) := by
    exact_mod_cast prod_pos (fun p hp => (hs p hp).1.pos)
  have he := discrepancy crt X S hs
  dsimp only at he ⊢
  rw [he,sub_lt_self_iff,mul_pos_iff_of_pos_left hq,Nat.cast_pos,card_pos]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨hi,hg⟩ := mem_filter.mp hk
    exact ⟨k,hi,(window X k hi).mp hg⟩
  · rintro ⟨k,hi,hp⟩
    exact ⟨k,mem_filter.mpr ⟨hi,(window X k hi).mpr hp⟩⟩

lemma equivalence (crt : H2) : H1 ↔ OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1.H2 := by
  constructor
  · intro h N
    obtain ⟨X,hX,he⟩ := h N
    obtain ⟨k,hk,hp⟩ := (block_iff crt X).mp he
    exact ⟨k,hX.le.trans (mem_Ico.mp hk).1,hp⟩
  · intro h B
    obtain ⟨k,hk,hp⟩ := h (B+1)
    exact ⟨k,by omega,(block_iff crt k).mpr ⟨k,mem_Ico.mpr ⟨le_rfl,by omega⟩,hp⟩⟩

theorem main : H1 → H2 → OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1.H2 :=
  fun h crt => (equivalence crt).mp h

end OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1_H2_R3

