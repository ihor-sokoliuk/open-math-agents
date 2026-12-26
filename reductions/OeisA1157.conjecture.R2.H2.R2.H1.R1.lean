import OMAReductions.R_OeisA1157_conjecture_R2_H2_R2
import Mathlib

/-!
# Restricting the first two unmatched divisors

Credit: @ihor-sokoliuk
The inherited sieve is due to @Wineondili in reductions/OeisA1157.conjecture.R2.H2.R2.lean.
The reciprocal identity used below is from reductions/OeisA1157.conjecture.R2.lean
by @Pockenauer-AI. The unmatched prime-power and tail arguments below are new.
-/

open ArithmeticFunction Finset

namespace OMA.R_OeisA1157_conjecture_R2_H2_R2_H1_R1

/-- Keep the sieve, but only for pairs with two sufficiently close first unmatched
divisors, both beyond the candidate exponent. -/
def H1 : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → n.primeFactors ≠ m.primeFactors →
    sigma 1 n * m ≠ sigma 1 m * n →
    let D := Nat.dist (sigma 1 n * (m / n.gcd m)) (sigma 1 m * (n / n.gcd m))
    ∀ r ∈ D.primeFactors,
      (∀ ℓ : ℕ, ℓ.Prime → ℓ - 1 ∣ r - 1 → ℓ ∣ D) →
      (∀ p : ℕ, p.Prime → p ≠ r → ¬ r ∣ p - 1 →
        (sigma 1 n).factorization p + r * m.factorization p =
        (sigma 1 m).factorization p + r * n.factorization p) →
      (let A := n.divisors \ m.divisors
       let B := m.divisors \ n.divisors
       ∃ h j p q : ℕ, p.Prime ∧ q.Prime ∧
         m.factorization p < n.factorization p ∧ n.factorization q < m.factorization q ∧
         r < h ∧ h < j ∧ (r - 1) * j ^ r < (j + (r - 1)) * h ^ r ∧
         ((IsLeast (A : Set ℕ) h ∧ IsLeast (B : Set ℕ) j ∧
           h = p ^ (m.factorization p + 1) ∧ j = q ^ (n.factorization q + 1)) ∨
          (IsLeast (B : Set ℕ) h ∧ IsLeast (A : Set ℕ) j ∧
           h = q ^ (n.factorization q + 1) ∧ j = p ^ (m.factorization p + 1)))) →
      sigma r n * m ^ r ≠ sigma r m * n ^ r

/-- A strict finite tail estimate, independent of the divisor problem. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (c s : ℕ), 0 < c → 0 < s → (∀ d ∈ S, c < d) →
    (∑ d ∈ S, 1 / (d : ℚ) ^ (s + 1)) < 1 / ((s : ℚ) * (c : ℚ) ^ s)

lemma odd_tail (S : Finset ℕ) (c : ℕ) (hc : 0 < c)
    (hS : ∀ d ∈ S, c < d ∧ ¬ 2 ∣ d) :
    (∑ d ∈ S, 1 / (d : ℚ) ^ 2) < 1 / (2 * (c : ℚ)) := by
  induction S using Finset.induction_on_min generalizing c with
  | empty => rw [sum_empty]; positivity
  | insert d S hmin ih =>
    obtain ⟨hd, _⟩ := hS d (mem_insert_self _ _)
    have hd' : 0 < d := by omega
    rw [sum_insert (fun h => (hmin d h).false)]
    refine lt_of_lt_of_le (add_lt_add_right (ih (d + 1) (by omega) ?_) _) ?_
    · intro a ha
      have ha' := (hS a (mem_insert_of_mem ha)).2
      have := (hS d (mem_insert_self _ _)).2
      have := hmin a ha
      omega
    · have hcd : (c : ℚ) + 1 ≤ d := by exact_mod_cast hd
      push_cast
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hcd (sq_nonneg (d : ℚ)),
        mul_le_mul_of_nonneg_right hcd (Nat.cast_nonneg (α := ℚ) d)]

lemma quadratic (x : ℚ) (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℚ) * x + (n : ℚ) * (n - 1 : ℚ) * x ^ 2 / 2 ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ (1 + x) n]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    have hp : 0 ≤ (n : ℚ) * (n - 1 : ℚ) := by
      cases n <;> simp
      positivity
    nlinarith [mul_nonneg hp (pow_nonneg hx 3)]

lemma gap_large (h : ℕ) (hh : 6 ≤ h) :
    (h + 1 + (h - 1)) * h ^ h ≤ (h - 1) * (h + 1) ^ h := by
  have h6 : (6 : ℚ) ≤ h := by exact_mod_cast hh
  have hp : 0 < (h : ℚ) := by linarith
  have hm : 0 < (h : ℚ) - 1 := by linarith
  have hb := quadratic (1 / (h : ℚ)) (by positivity) h
  have ht : 2 * (h : ℚ) / (h - 1 : ℚ) ≤ (((h : ℚ) + 1) / h) ^ h := by
    rw [show ((h : ℚ) + 1) / h = 1 + 1 / (h : ℚ) by field_simp]
    refine le_trans ?_ hb
    field_simp
    nlinarith
  rw [div_pow, div_le_div_iff₀ hm (by positivity)] at ht
  rw [show h + 1 + (h - 1) = 2 * h by omega, mul_comm (h - 1)]
  have ht' : 2 * (h : ℚ) * h ^ h ≤ ((h : ℚ) + 1) ^ h * ((h - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
    exact ht
  exact_mod_cast ht'

lemma prefix_bound (tail : H2) (S U : Finset ℕ) (c s : ℕ)
    (hc : 0 < c) (hs : 0 < s) (hcover : ∀ d ∈ S, d ≤ c → d ∈ U) :
    (∑ d ∈ S, 1 / (d : ℚ) ^ (s + 1)) <
      (∑ d ∈ U, 1 / (d : ℚ) ^ (s + 1)) + 1 / ((s : ℚ) * (c : ℚ) ^ s) := by
  rw [← sum_filter_add_sum_filter_not S (fun d => d ≤ c)]
  apply add_lt_add_of_le_of_lt
  · refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (by intros; positivity)
    exact hcover d (mem_filter.mp hd).1 (mem_filter.mp hd).2
  · exact tail _ _ _ hc hs (fun d hd => lt_of_not_ge (mem_filter.mp hd).2)

lemma gap (tail : H2) (S : Finset ℕ) (h c s : ℕ)
    (hh : 0 < h) (hc : 0 < c) (hs : 0 < s) (hmin : ∀ d ∈ S, c ≤ d)
    (hle : 1 / (h : ℚ) ^ (s + 1) ≤ ∑ d ∈ S, 1 / (d : ℚ) ^ (s + 1)) :
    s * c ^ (s + 1) < (c + s) * h ^ (s + 1) := by
  have hb := prefix_bound tail S {c} c s hc hs
    (fun d hd hdc => mem_singleton.mpr (hdc.antisymm (hmin d hd)))
  rw [sum_singleton] at hb
  have he : 1 / (c : ℚ) ^ (s + 1) + 1 / ((s : ℚ) * (c : ℚ) ^ s) =
      ((c : ℚ) + s) / ((s : ℚ) * (c : ℚ) ^ (s + 1)) := by
    rw [pow_succ]
    field_simp
    ring
  rw [he] at hb
  have hq := hle.trans_lt hb
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hq
  rw [one_mul] at hq
  exact_mod_cast hq

/-- A prime exponent cannot even coincide with the leading unmatched divisor.
For 2 there are only odd denominators opposite it. For 3 and 5 cut at 7. -/
lemma strict (tail : H2) (S : Finset ℕ) (h r : ℕ)
    (hh : 0 < h) (hr : r.Prime) (hmin : ∀ d ∈ S, h < d ∧ ¬ h ∣ d)
    (hle : 1 / (h : ℚ) ^ r ≤ ∑ d ∈ S, 1 / (d : ℚ) ^ r) : r < h := by
  have hr2 := hr.two_le
  obtain _ | s := r
  · omega
  have hs : 0 < s := by omega
  have hlt := hle.trans_lt (tail S h s hh hs (fun d hd => (hmin d hd).1))
  rw [pow_succ, div_lt_div_iff₀ (by positivity) (by positivity), one_mul, one_mul,
    mul_comm ((h : ℚ) ^ s)] at hlt
  have hsh : s < h := by
    exact_mod_cast (lt_of_mul_lt_mul_right hlt (by positivity))
  by_contra hfail
  have he : h = s + 1 := by omega
  have hp : h.Prime := he.symm ▸ hr
  by_cases h6 : 6 ≤ h
  · have hg := gap tail S h (h + 1) s hh (by omega) hs (fun d hd => (hmin d hd).1) hle
    have hgl := gap_large h h6
    rw [show h - 1 = s by omega] at hgl
    rw [← he] at hg
    exact hg.not_ge hgl
  have h2 : 2 ≤ h := by omega
  interval_cases h
  · have := odd_tail S 2 (by decide) hmin
    have es : s = 1 := by omega
    subst s
    norm_num at hle this
    exact this.not_ge hle
  · have hb := prefix_bound tail S {4, 5, 7} 7 2 (by decide) (by decide) (by
      intro d hd hd7
      obtain ⟨hlt', hnd⟩ := hmin d hd
      simp only [mem_insert, mem_singleton]
      omega)
    have es : s = 2 := by omega
    subst s
    have := hle.trans_lt hb
    norm_num at this
  · exact (show ¬ Nat.Prime 4 by decide) hp
  · have hb := prefix_bound tail S {6, 7} 7 4 (by decide) (by decide) (by
      intro d hd hd7
      have := (hmin d hd).1
      simp only [mem_insert, mem_singleton]
      omega)
    have es : s = 4 := by omega
    subst s
    have := hle.trans_lt hb
    norm_num at this

lemma first_power {n m h : ℕ} (hm : 0 < m)
    (hh : IsLeast ((n.divisors \ m.divisors : Finset ℕ) : Set ℕ) h) :
    ∃ p : ℕ, p.Prime ∧ m.factorization p < n.factorization p ∧
      h = p ^ (m.factorization p + 1) := by
  obtain ⟨hn, hnm⟩ := mem_sdiff.mp hh.1
  have hhpos := Nat.pos_of_mem_divisors hn
  have hnd : ¬ h ∣ m := fun hd => hnm (Nat.mem_divisors.mpr ⟨hd, hm.ne'⟩)
  obtain ⟨hdn, hn0⟩ := Nat.mem_divisors.mp hn
  obtain ⟨p, hp⟩ : ∃ p, m.factorization p < h.factorization p := by
    by_contra! hle
    exact hnd ((Nat.factorization_le_iff_dvd hhpos.ne' hm.ne').mp hle)
  have hprime : p.Prime := by
    by_contra hnp
    rw [Nat.factorization_eq_zero_of_not_prime h hnp] at hp
    omega
  have hd := (hprime.pow_dvd_iff_le_factorization hhpos.ne').mpr (Nat.succ_le_of_lt hp)
  have hdn' := hd.trans hdn
  refine ⟨p, hprime, (hprime.pow_dvd_iff_le_factorization hn0).mp hdn', ?_⟩
  refine le_antisymm (hh.2 ?_) (Nat.le_of_dvd hhpos hd)
  exact mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨hdn', hn0⟩, fun he =>
    Nat.pow_succ_factorization_not_dvd hm.ne' hprime (Nat.mem_divisors.mp he).1⟩

lemma matching {n m r : ℕ} (hn : 0 < n) (hm : 0 < m)
    (he : sigma r n * m ^ r = sigma r m * n ^ r) :
    (∑ d ∈ n.divisors \ m.divisors, 1 / (d : ℚ) ^ r) =
      ∑ d ∈ m.divisors \ n.divisors, 1 / (d : ℚ) ^ r := by
  have he' : (∑ d ∈ n.divisors, 1 / (d : ℚ) ^ r) =
      ∑ d ∈ m.divisors, 1 / (d : ℚ) ^ r := by
    rw [← OMA.R_OeisA1157_conjecture_R2.ratio_eq_sum r n hn,
      ← OMA.R_OeisA1157_conjecture_R2.ratio_eq_sum r m hm,
      div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast he
  rw [← sdiff_inter_self_left n.divisors m.divisors, sum_sdiff_eq_sub inter_subset_left,
    ← sdiff_inter_self_left m.divisors n.divisors, sum_sdiff_eq_sub inter_subset_left,
    inter_comm m.divisors n.divisors, he']

lemma oriented (tail : H2) {n m r h : ℕ} (hn : 0 < n) (hm : 0 < m) (hr : r.Prime)
    (he : sigma r n * m ^ r = sigma r m * n ^ r)
    (hh : h ∈ n.divisors \ m.divisors)
    (hle : ∀ d ∈ m.divisors \ n.divisors, h ≤ d) :
    ∃ j : ℕ, r < h ∧ h < j ∧ (r - 1) * j ^ r < (j + (r - 1)) * h ^ r ∧
      IsLeast ((m.divisors \ n.divisors : Finset ℕ) : Set ℕ) j := by
  have hhpos := Nat.pos_of_mem_divisors (mem_sdiff.mp hh).1
  have hsum : 1 / (h : ℚ) ^ r ≤ ∑ d ∈ m.divisors \ n.divisors, 1 / (d : ℚ) ^ r := by
    rw [← matching hn hm he]
    exact single_le_sum (f := fun d : ℕ => 1 / (d : ℚ) ^ r) (by intros; positivity) hh
  have hsmall : ∀ d ∈ m.divisors \ n.divisors, h < d ∧ ¬ h ∣ d := by
    intro d hd
    have hnd : ¬ h ∣ d := fun ha => (mem_sdiff.mp hh).2 (Nat.mem_divisors.mpr
      ⟨ha.trans (Nat.mem_divisors.mp (mem_sdiff.mp hd).1).1, hm.ne'⟩)
    exact ⟨(hle d hd).lt_of_ne (fun heq => hnd (dvd_of_eq heq)), hnd⟩
  have hrh := strict tail _ _ _ hhpos hr hsmall hsum
  let B := m.divisors \ n.divisors
  have hne : B.Nonempty := by
    by_contra h
    have hem : m.divisors \ n.divisors = ∅ := not_nonempty_iff_eq_empty.mp h
    rw [hem, sum_empty] at hsum
    exact hsum.not_gt (by positivity)
  let j := B.min' hne
  have hj : IsLeast (B : Set ℕ) j := ⟨B.min'_mem hne, fun d hd => B.min'_le d hd⟩
  have hhj := (hsmall j hj.1).1
  refine ⟨j, hrh, hhj, ?_, hj⟩
  have hr2 := hr.two_le
  obtain _ | s := r
  · omega
  exact gap tail B h j s hhpos (hhpos.trans hhj) (by omega) (fun d hd => hj.2 hd) hsum

theorem main : H1 → H2 → OMA.R_OeisA1157_conjecture_R2_H2_R2.H1 := by
  intro restricted tail n m hn hm hs hf
  dsimp only
  intro r hr haux hval he
  refine restricted n m hn hm hs hf r hr haux hval ?_ he
  have hpr := (Nat.mem_primeFactors.mp hr).1
  let A := n.divisors \ m.divisors
  let B := m.divisors \ n.divisors
  have hne : (A ∪ B).Nonempty := by
    by_cases hd : n ∣ m
    · have hn' : ¬ m ∣ n := fun h => hs (congrArg Nat.primeFactors (Nat.dvd_antisymm hd h))
      exact ⟨m, mem_union_right _ (mem_sdiff.mpr
        ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, hm.ne'⟩, fun h => hn' (Nat.mem_divisors.mp h).1⟩)⟩
    · exact ⟨n, mem_union_left _ (mem_sdiff.mpr
        ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, hn.ne'⟩, fun h => hd (Nat.mem_divisors.mp h).1⟩)⟩
  let h := (A ∪ B).min' hne
  have hA : ∀ d ∈ A, h ≤ d := fun d hd => min'_le _ d (mem_union_left _ hd)
  have hB : ∀ d ∈ B, h ≤ d := fun d hd => min'_le _ d (mem_union_right _ hd)
  rcases mem_union.mp ((A ∪ B).min'_mem hne) with ha | hb
  · have hh : IsLeast (A : Set ℕ) h := ⟨ha, fun d hd => hA d hd⟩
    obtain ⟨j, hrh, hhj, hg, hj⟩ := oriented tail hn hm hpr he ha hB
    obtain ⟨p, hp, hpn, heq⟩ := first_power hm hh
    obtain ⟨q, hq, hqm, jeq⟩ := first_power hn hj
    exact ⟨h, j, p, q, hp, hq, hpn, hqm, hrh, hhj, hg, Or.inl ⟨hh, hj, heq, jeq⟩⟩
  · have hh : IsLeast (B : Set ℕ) h := ⟨hb, fun d hd => hB d hd⟩
    obtain ⟨j, hrh, hhj, hg, hj⟩ := oriented tail hm hn hpr he.symm hb hA
    obtain ⟨q, hq, hqm, heq⟩ := first_power hn hh
    obtain ⟨p, hp, hpn, jeq⟩ := first_power hm hj
    exact ⟨h, j, p, q, hp, hq, hpn, hqm, hrh, hhj, hg, Or.inr ⟨hh, hj, heq, jeq⟩⟩

end OMA.R_OeisA1157_conjecture_R2_H2_R2_H1_R1

