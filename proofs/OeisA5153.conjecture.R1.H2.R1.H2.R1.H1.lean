import OMAReductions.R_OeisA5153_conjecture_R1_H2_R1_H2_R1

-- Credit: @ihor-sokoliuk

/-!
Remove a largest prime P, without assuming it occurs only once.
Every divisor supported below a tested prime survives the removal.
When restoring P, the divisors below P and the scaled earlier divisors
of the quotient are disjoint. This uses the no-gap lemma of
reductions/OeisA5153.conjecture.R1.H2.R1.lean.
-/

open Finset OMA.R_OeisA5153_conjecture_R1_H2_R1_H2_R1

private theorem adjoin_prime {p b : ℕ} (hp : p.Prime) (hb : 0 < b)
    (good : Nat.IsPractical b) (lim : p ≤ (∑ i ∈ b.divisors, i) + 1) :
    ∀ d ∈ (p*b).divisors, d ≤ (∑ t ∈ (p*b).divisors.filter (· < d), t) + 1 := by
  intro d hd
  have hq : 0 < p*b := Nat.mul_pos hp.pos hb
  have hdv := (Nat.mem_divisors.mp hd).1
  by_cases hpd : p ∣ d
  · obtain ⟨a, rfl⟩ := hpd
    have ha : a ∈ b.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hdv, hb.ne'⟩
    have ha' := Nat.pos_of_mem_divisors ha
    let A := (p*b).divisors.filter (· < p)
    let B := b.divisors.filter (· < a)
    let T := B.image (p * ·)
    have hsmall : p ≤ (∑ t ∈ A, t) + 1 := base_gap hq hb (dvd_mul_left ..) good lim
    have hstep : a ≤ (∑ t ∈ B, t) + 1 :=
      (OMA.R_OeisA5153_conjecture_R1_H2_R1.noGap_iff hb).mpr good a ha
    have hdis : Disjoint A T := by
      apply disjoint_left.mpr
      intro t ht ht'
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ht'
      have hx' := Nat.pos_of_mem_divisors (mem_filter.mp hx).1
      exact (not_lt_of_ge (Nat.le_mul_of_pos_right p hx')) (mem_filter.mp ht).2
    have sub : A ∪ T ⊆ (p*b).divisors.filter (· < p*a) := by
      intro t ht
      rcases mem_union.mp ht with h | h
      · obtain ⟨hdiv, hlt⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hdiv, hlt.trans_le (Nat.le_mul_of_pos_right p ha')⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
        obtain ⟨hx', hlt⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨Nat.mul_dvd_mul_left p (Nat.mem_divisors.mp hx').1, hq.ne'⟩,
          Nat.mul_lt_mul_of_pos_left hlt hp.pos⟩
    have inj : Set.InjOn (p * ·) (B : Set ℕ) :=
      fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he
    have hsum : (∑ i ∈ T, i) = p * ∑ i ∈ B, i := by
      dsimp [T]
      rw [sum_image inj, mul_sum]
    have hle := OMA.R_OeisA5153_conjecture_R1_H2_R1_H2_R1.sum_mono sub
    rw [sum_union hdis, hsum] at hle
    have hmul := Nat.mul_le_mul_left p hstep
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · have hdb : d ∣ b := (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hdv
    have hle := single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨hdb, hb.ne'⟩)
    exact base_gap hq hb (dvd_mul_left ..) good (Nat.le_succ_of_le hle)

private theorem remove_subset {p b r : ℕ} (hp : p.Prime) (hb : 0 < b) (hr : r ≤ p) :
    ((p*b).divisors.filter fun t => ∀ s ∈ t.primeFactors, s < r) ⊆
      b.divisors.filter fun t => ∀ s ∈ t.primeFactors, s < r := by
  intro t ht
  obtain ⟨hd, hs⟩ := mem_filter.mp ht
  have ht' := Nat.pos_of_mem_divisors hd
  have hn : ¬ p ∣ t := fun h => (not_lt_of_ge hr) (hs p (hp.mem_primeFactors h ht'.ne'))
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨(hp.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left
      (Nat.mem_divisors.mp hd).1, hb.ne'⟩, hs⟩

theorem OMA.solution : OMA.R_OeisA5153_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq test
    by_cases h : 1 < q
    · obtain ⟨p, hp, hmax⟩ := exists_max_image _ id (Nat.nonempty_primeFactors.mpr h)
      obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
      obtain ⟨b, rfl⟩ := hd
      have hb : 0 < b := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hq)
      have hlt : b < p*b := by simpa using Nat.mul_lt_mul_of_pos_right hpr.one_lt hb
      have old : Nat.IsPractical b := by
        apply (OMA.R_OeisA5153_conjecture_R1_H2_R1.noGap_iff hb).mp
        apply ih b hlt hb
        intro r hr
        have hr' : r ∈ (p*b).primeFactors := Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hr, (Nat.dvd_of_mem_primeFactors hr).trans
            (dvd_mul_left ..), hq.ne'⟩
        exact (test r hr').trans (Nat.add_le_add_right
          (OMA.R_OeisA5153_conjecture_R1_H2_R1_H2_R1.sum_mono (remove_subset hpr hb (hmax r hr'))) 1)
      apply adjoin_prime hpr hb old
      exact (test p hp).trans (Nat.add_le_add_right
        (OMA.R_OeisA5153_conjecture_R1_H2_R1_H2_R1.sum_mono ((remove_subset hpr hb (le_refl p)).trans
          (filter_subset _ _))) 1)
    · have : q = 1 := by omega
      subst q
      intro d hd
      have := Nat.le_of_dvd (by decide : 0 < 1) (Nat.mem_divisors.mp hd).1
      omega
