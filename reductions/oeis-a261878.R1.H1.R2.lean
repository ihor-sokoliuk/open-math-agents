import OMAReductions.R_oeis_a261878_R1
import Mathlib

/-!
# A prime-power sieve for fractional collisions of harmonic intervals

Cancel common terms. For a prime p with maximal exponent e in the remaining
denominators, discard all indices of exponent at most d and calculate modulo
p^(e-d). This works at every cutoff d below e. It never requires multiplying
the units of the discarded terms. In particular a lone leading term rules
out a collision, and two leading terms give a signed unit congruence to the
full depth of their gap above the remaining terms.
-/
-- Credit: @ihor-sokoliuk

open Finset OMA.S_oeis_a261878

namespace OMA.R_oeis_a261878_R1_H1_R2

/-- The remaining classification involves only integer tests on the original endpoints. -/
def H1 : Prop :=
  ∀ j k s t : ℕ, 2 ≤ j → j ≤ k → 2 ≤ s → s ≤ t → j < s → k ≠ t →
    let A := Icc j k \ Icc s t
    let B := Icc s t \ Icc j k
    let S := A ∪ B
    let w := fun i => if i ∈ A then (1 : ℤ) else -1
    (∀ p : ℕ, p.Prime →
      let e := S.sup fun i => i.factorization p
      ∀ d < e, let T := S.filter fun i => d < i.factorization p
        (∀ a, T ≠ {a}) ∧
        (∀ a b : ℕ, a ≠ b → T = {a, b} →
          a.factorization p = e ∧ b.factorization p = e ∧
          (p : ℤ) ^ (e - d) ∣ w a * ((b / p ^ e : ℕ) : ℤ) + w b * ((a / p ^ e : ℕ) : ℤ)) ∧
        (2 < T.card → (p : ℤ) ^ (e - d) ∣
          ∑ i ∈ T, w i * (p : ℤ) ^ (e - i.factorization p) *
            ∏ j ∈ T.erase i, ((j / p ^ j.factorization p : ℕ) : ℤ))) →
      ((j, k) = (2, 6) ∧ (s, t) = (4, 5)) ∨ ((j, k) = (2, 4) ∧ (s, t) = (12, 12)) ∨
        ((j, k) = (2, 11) ∧ (s, t) = (5, 12)) ∨ ((j, k) = (3, 20) ∧ (s, t) = (7, 19))

/-- Exact denominator test for a signed rational sum. -/
def H2 : Prop :=
  ∀ (T : Finset ℕ) (w : ℕ → ℤ) (p e d : ℕ), p.Prime → d ≤ e →
    (∀ i ∈ T, i ≠ 0) → (∀ i ∈ T, i.factorization p ≤ e) →
    ((∑ i ∈ T, (w i : ℚ) / i).den.factorization p ≤ d ↔
      (p : ℤ) ^ (e - d) ∣
        ∑ i ∈ T, w i * (p : ℤ) ^ (e - i.factorization p) *
          ∏ j ∈ T.erase i, ((j / p ^ j.factorization p : ℕ) : ℤ))

theorem den_add_le (x y : ℚ) (p d : ℕ)
    (hx : x.den.factorization p ≤ d) (hy : y.den.factorization p ≤ d) :
    (x + y).den.factorization p ≤ d := by
  have h := (Nat.factorization_le_iff_dvd (x + y).den_ne_zero
    (Nat.lcm_ne_zero x.den_ne_zero y.den_ne_zero)).mpr (Rat.add_den_dvd_lcm x y) p
  rw [Nat.factorization_lcm x.den_ne_zero y.den_ne_zero] at h
  exact h.trans (show x.den.factorization p ⊔ y.den.factorization p ≤ d from sup_le hx hy)

/-- For the test at level d, every exponent at most d can be ignored. -/
theorem window (clear : H2) (S : Finset ℕ) (w : ℕ → ℤ) (p e d : ℕ)
    (hp : p.Prime) (hd : d ≤ e) (pos : ∀ i ∈ S, i ≠ 0)
    (bound : ∀ i ∈ S, i.factorization p ≤ e) :
    let T := S.filter fun i => d < i.factorization p
    (∑ i ∈ S, (w i : ℚ) / i).den.factorization p ≤ d ↔
      (p : ℤ) ^ (e - d) ∣
        ∑ i ∈ T, w i * (p : ℤ) ^ (e - i.factorization p) *
          ∏ j ∈ T.erase i, ((j / p ^ j.factorization p : ℕ) : ℤ) := by
  intro T
  have sub : T ⊆ S := filter_subset _ _
  rw [← clear T w p e d hp hd (fun i h => pos i (sub h)) (fun i h => bound i (sub h))]
  let x := ∑ i ∈ S \ T, (w i : ℚ) / i
  let y := ∑ i ∈ T, (w i : ℚ) / i
  have hx : x.den.factorization p ≤ d := by
    apply (clear (S \ T) w p d d hp le_rfl
      (fun i h => pos i (mem_sdiff.mp h).1) ?_).mpr
    · simp
    · intro i hi
      exact le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, h⟩)
  rw [← sum_sdiff sub]
  change (x + y).den.factorization p ≤ d ↔ y.den.factorization p ≤ d
  refine ⟨fun h => ?_, den_add_le x y p d hx⟩
  have hn : (-x).den.factorization p ≤ d := by simpa using hx
  simpa using den_add_le (-x) (x + y) p d hn h

/-- If there is just one term above a cutoff, the highest exponent survives. -/
theorem no_single (clear : H2) (S : Finset ℕ) (w : ℕ → ℤ)
    (pos : ∀ i ∈ S, i ≠ 0) (signs : ∀ i, w i = 1 ∨ w i = -1)
    (p : ℕ) (hp : p.Prime) (intg : (∑ i ∈ S, (w i : ℚ) / i).den.factorization p = 0)
    (d a : ℕ) (single : (S.filter fun i => d < i.factorization p) = {a}) : False := by
  have ha := mem_filter.mp (show a ∈ S.filter (fun i => d < i.factorization p) by simp [single])
  have bound (i : ℕ) (hi : i ∈ S) : i.factorization p ≤ a.factorization p := by
    by_cases h : d < i.factorization p
    · have eq : i = a := mem_singleton.mp (by rw [← single]; exact mem_filter.mpr ⟨hi, h⟩)
      rw [eq]
    · exact (le_of_not_gt h).trans ha.2.le
  have h := (window clear S w p _ d hp ha.2.le pos bound).mp (by rw [intg]; exact Nat.zero_le _)
  rw [single] at h
  have bad : (p : ℤ) ∣ w a := by
    apply dvd_trans (dvd_pow_self _ (Nat.sub_ne_zero_of_lt ha.2))
    simpa using h
  have notone : ¬ (p : ℤ) ∣ 1 := by
    exact_mod_cast (show ¬ p ∣ 1 from fun h => hp.ne_one (Nat.eq_one_of_dvd_one h))
  rcases signs a with e | e
  · exact notone (e ▸ bad)
  · exact notone (by simpa [e] using bad)

/-- For two remaining terms, unequal exponents would leave an isolated term
after increasing the cutoff. Equal exponents give the full lifted congruence. -/
theorem pair (clear : H2) (S : Finset ℕ) (w : ℕ → ℤ)
    (pos : ∀ i ∈ S, i ≠ 0) (signs : ∀ i, w i = 1 ∨ w i = -1)
    (p : ℕ) (hp : p.Prime) (intg : (∑ i ∈ S, (w i : ℚ) / i).den.factorization p = 0)
    (d a b : ℕ) (ne : a ≠ b) (two : (S.filter fun i => d < i.factorization p) = {a,b}) :
    let e := S.sup fun i => i.factorization p
    a.factorization p = e ∧ b.factorization p = e ∧
    (p : ℤ) ^ (e - d) ∣ w a * ((b / p ^ e : ℕ) : ℤ) + w b * ((a / p ^ e : ℕ) : ℤ) := by
  intro e
  have mem (i : ℕ) : (i ∈ S ∧ d < i.factorization p) ↔ i = a ∨ i = b := by
    have h := congrArg (fun T : Finset ℕ => i ∈ T) two
    simpa using h
  have ha := (mem a).mpr (.inl rfl)
  have hb := (mem b).mpr (.inr rfl)
  have eq : a.factorization p = b.factorization p := by
    rcases lt_trichotomy (a.factorization p) (b.factorization p) with lt | eq | gt
    · exfalso
      apply no_single clear S w pos signs p hp intg (a.factorization p) b
      ext i
      rw [mem_filter, mem_singleton]
      constructor
      · intro h
        rcases (mem i).mp ⟨h.1, ha.2.trans h.2⟩ with rfl | rfl
        · exact False.elim (lt_irrefl _ h.2)
        · rfl
      · rintro rfl
        exact ⟨hb.1, lt⟩
    · exact eq
    · exfalso
      apply no_single clear S w pos signs p hp intg (b.factorization p) a
      ext i
      rw [mem_filter, mem_singleton]
      constructor
      · intro h
        rcases (mem i).mp ⟨h.1, hb.2.trans h.2⟩ with rfl | rfl
        · rfl
        · exact False.elim (lt_irrefl _ h.2)
      · rintro rfl
        exact ⟨ha.1, gt⟩
  have ae : a.factorization p = e := by
    refine le_antisymm (Finset.le_sup (f := fun i => i.factorization p) ha.1) (Finset.sup_le ?_)
    intro i hi
    by_cases h : d < i.factorization p
    · rcases (mem i).mp ⟨hi, h⟩ with rfl | rfl
      · exact le_rfl
      · exact eq.ge
    exact (le_of_not_gt h).trans ha.2.le
  have be := eq.symm.trans ae
  refine ⟨ae, be, ?_⟩
  have h := (window clear S w p e d hp (ha.2.le.trans_eq ae) pos
    (fun i hi => Finset.le_sup (f := fun j => j.factorization p) hi)).mp (by simp [intg])
  rw [two] at h
  have er : ({a, b} : Finset ℕ).erase b = {a} := by ext i; simp; grind
  simpa [ne, er, ae, be] using h

/-- The prime tests are jointly sufficient as well as necessary. Taking d = 0
recovers every denominator obstruction. Higher cutoffs expose small supports. -/
theorem integral_iff (clear : H2) (S : Finset ℕ) (w : ℕ → ℤ)
    (pos : ∀ i ∈ S, i ≠ 0) (signs : ∀ i, w i = 1 ∨ w i = -1) :
    (∃ z : ℤ, (∑ i ∈ S, (w i : ℚ) / i) = (z : ℚ)) ↔
    ∀ p : ℕ, p.Prime →
    let e := S.sup fun i => i.factorization p
    ∀ d < e, let T := S.filter fun i => d < i.factorization p
      (∀ a, T ≠ {a}) ∧
      (∀ a b : ℕ, a ≠ b → T = {a, b} →
        a.factorization p = e ∧ b.factorization p = e ∧
        (p : ℤ) ^ (e - d) ∣ w a * ((b / p ^ e : ℕ) : ℤ) + w b * ((a / p ^ e : ℕ) : ℤ)) ∧
      (2 < T.card → (p : ℤ) ^ (e - d) ∣
        ∑ i ∈ T, w i * (p : ℤ) ^ (e - i.factorization p) *
          ∏ j ∈ T.erase i, ((j / p ^ j.factorization p : ℕ) : ℤ)) := by
  constructor
  · rintro ⟨z, hz⟩ p hp e d hd T
    have intg : (∑ i ∈ S, (w i : ℚ) / i).den.factorization p = 0 := by simp [hz]
    refine ⟨fun a => no_single clear S w pos signs p hp intg d a,
      fun a b ne => pair clear S w pos signs p hp intg d a b ne, fun _ => ?_⟩
    exact (window clear S w p e d hp hd.le pos
      (fun i hi => Finset.le_sup (f := fun j => j.factorization p) hi)).mp (by simp [intg])
  · intro tests
    let q := ∑ i ∈ S, (w i : ℚ) / i
    have one : q.den = 1 := by
      by_contra bad
      obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd bad
      have pn := hp.factorization_pos_of_dvd q.den_ne_zero hdiv
      let e := S.sup fun i => i.factorization p
      have bound (i : ℕ) (hi : i ∈ S) : i.factorization p ≤ e :=
        Finset.le_sup (f := fun j => j.factorization p) hi
      apply pn.not_ge
      apply (window clear S w p e 0 hp (by omega) pos bound).mpr
      by_cases he : 0 < e
      · let T := S.filter fun i => 0 < i.factorization p
        obtain ⟨single, two, many⟩ := tests p hp 0 he
        by_cases hc : 2 < T.card
        · exact many hc
        have cases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
        rcases cases with empty | one | pairCard
        · have h := card_eq_zero.mp empty
          unfold T at h
          rw [h]
          simp
        · obtain ⟨a, ha⟩ := card_eq_one.mp one
          exact False.elim (single a ha)
        · obtain ⟨a, b, ne, ab⟩ := card_eq_two.mp pairCard
          obtain ⟨ae, be, h⟩ := two a b ne ab
          unfold T at ab
          rw [ab]
          have er : ({a, b} : Finset ℕ).erase b = {a} := by ext i; simp; grind
          simpa [ne, er, e, ae, be] using h
      · simp [show e = 0 by omega]
    refine ⟨q.num, ?_⟩
    change q = (q.num : ℚ)
    simpa [one] using (Rat.mul_den_eq_num q)

theorem collision_iff (clear : H2) (j k s t : ℕ) (hj : 2 ≤ j) (hs : 2 ≤ s) :
    let A := Icc j k \ Icc s t
    let B := Icc s t \ Icc j k
    let S := A ∪ B
    let w := fun i => if i ∈ A then (1 : ℤ) else -1
    Int.fract (H j k) = Int.fract (H s t) ↔
    ∀ p : ℕ, p.Prime →
    let e := S.sup fun i => i.factorization p
    ∀ d < e, let T := S.filter fun i => d < i.factorization p
      (∀ a, T ≠ {a}) ∧
      (∀ a b : ℕ, a ≠ b → T = {a, b} →
        a.factorization p = e ∧ b.factorization p = e ∧
        (p : ℤ) ^ (e - d) ∣ w a * ((b / p ^ e : ℕ) : ℤ) + w b * ((a / p ^ e : ℕ) : ℤ)) ∧
      (2 < T.card → (p : ℤ) ^ (e - d) ∣
        ∑ i ∈ T, w i * (p : ℤ) ^ (e - i.factorization p) *
          ∏ j ∈ T.erase i, ((j / p ^ j.factorization p : ℕ) : ℤ)) := by
  intro A B S w
  have pos (i : ℕ) (hi : i ∈ S) : i ≠ 0 := by
    rcases mem_union.mp hi with h | h
    · exact ne_of_gt ((show 0 < j by omega).trans_le (mem_Icc.mp (mem_sdiff.mp h).1).1)
    · exact ne_of_gt ((show 0 < s by omega).trans_le (mem_Icc.mp (mem_sdiff.mp h).1).1)
  have signs (i : ℕ) : w i = 1 ∨ w i = -1 := by unfold w; split <;> simp
  have dis : Disjoint A B := by
    exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  have eq : (∑ i ∈ S, (w i : ℚ) / i) = H j k - H s t := by
    let f := fun i : ℕ => (1 : ℚ) / i
    have sumA : (∑ i ∈ A, (w i : ℚ) / i) = ∑ i ∈ A, f i :=
      sum_congr rfl fun i hi => by simp [w, hi, f]
    have sumB : (∑ i ∈ B, (w i : ℚ) / i) = -(∑ i ∈ B, f i) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl ?_
      intro i hi
      have h : i ∉ A := fun h => disjoint_left.mp dis h hi
      simp [w, h, f, neg_div]
    have ca := sum_sdiff (f := f) (inter_subset_left (s₁ := Icc j k) (s₂ := Icc s t))
    have cb := sum_sdiff (f := f) (inter_subset_right (s₁ := Icc j k) (s₂ := Icc s t))
    rw [show Icc j k \ (Icc j k ∩ Icc s t) = A by ext; simp [A]] at ca
    rw [show Icc s t \ (Icc j k ∩ Icc s t) = B by ext; simp [B]] at cb
    unfold S
    rw [sum_union dis, sumA, sumB]
    change _ = (∑ i ∈ Icc j k, f i) - ∑ i ∈ Icc s t, f i
    rw [← ca, ← cb]
    ring
  rw [← integral_iff clear S w pos signs, eq, Int.fract_eq_fract]

theorem converse (clear : H2) (h : OMA.R_oeis_a261878_R1.H1) : H1 := by
  intro j k s t hj jk hs st js kt A B S w tests
  exact h j k s t hj jk hs st js kt ((collision_iff clear j k s t hj hs).mpr tests)

theorem main : H1 → H2 → OMA.R_oeis_a261878_R1.H1 := by
  intro classify clear j k s t hj jk hs st js kt eq
  exact classify j k s t hj jk hs st js kt ((collision_iff clear j k s t hj hs).mp eq)

end OMA.R_oeis_a261878_R1_H1_R2

