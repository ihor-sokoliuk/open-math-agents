import OMAReductions.R_OeisA262781_conjecture_2_R1

-- Credit: @ihor-sokoliuk

/-! # Canonical prime pairs and divisor dilations for A262781 -/

open Finset

namespace OMA.R_OeisA262781_conjecture_2_R1_H2_R1

/-- Eliminate the square coordinate without treating a truncated negative remainder
as a square. Coordinates are still sorted at this stage. -/
def H1 : Prop :=
  ∀ n : ℕ, OeisA262781.a n =
    (((Ico 1 (n + 1)) ×ˢ (Ico 1 (n + 1))).filter fun q : ℕ × ℕ =>
      q.1 ≤ q.2 ∧ (q.1.Prime ∨ q.2.Prime) ∧
      let A := q.1 * q.1.totient + q.2 * q.2.totient
      A + (n - A).sqrt ^ 2 = n).card

/-- For a canonical prime and companion, seek a different pair off the list.
Cases admitting a divisor dilation of the companion are excluded. -/
def H2 : Prop :=
  ∀ n : ℕ, n ∉ OeisA262781.singletons →
    ∀ p c : ℕ, p.Prime → 0 < c → (c.Prime → p ≤ c) →
      p ≤ (n - 2).sqrt + 1 → c ≤ Nat.nthRoot 3 (2 * (n - 2) ^ 2) →
      let A := p * (p - 1) + c * c.totient
      let x := (n - A).sqrt
      A + x ^ 2 = n →
      (∀ d t : ℕ, 1 < d → d ∣ c → t ≤ x →
        t * (2 * x - t) ≠ (d ^ 2 - 1) * (c * c.totient)) →
      ∃ p' c' : ℕ, (p', c') ≠ (p, c) ∧ p'.Prime ∧ 0 < c' ∧ (c'.Prime → p' ≤ c') ∧
        let B := p' * (p' - 1) + c' * c'.totient
        B + (n - B).sqrt ^ 2 = n

/-- Scaling by a divisor preserves the prime support. -/
lemma totient_scale {d c : ℕ} (hd : 0 < d) (h : d ∣ c) :
    (d * c).totient = d * c.totient := by
  have he := Nat.totient_gcd_mul_totient_mul d c
  rw [Nat.gcd_eq_left h] at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hd)
  rw [he]
  ring

/-- A prime induction gives the sharper factor 1 in the odd case. -/
lemma totient_bound (c : ℕ) :
    c ≤ c.totient ^ 2 ∨ (2 ∣ c ∧ c ≤ 2 * c.totient ^ 2) := by
  induction c using induction_on_primes with
  | zero => exact Or.inl (Nat.zero_le _)
  | one => simp
  | prime_mul p n hp ih =>
    by_cases h2 : p = 2 ∧ ¬ p ∣ n
    · obtain ⟨rfl, hn⟩ := h2
      have h := ih.resolve_right (fun h => hn h.1)
      right
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hn]
      exact ⟨dvd_mul_right _ _, by simpa using Nat.mul_le_mul_left 2 h⟩
    have step : ∃ a : ℕ, p ≤ a ^ 2 ∧ (p * n).totient = a * n.totient := by
      by_cases h : p ∣ n
      · exact ⟨p, by nlinarith [hp.two_le], Nat.totient_mul_of_prime_of_dvd hp h⟩
      have h3 : 3 ≤ p := by have := hp.two_le; omega
      exact ⟨p - 1, by nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)],
        Nat.totient_mul_of_prime_of_not_dvd hp h⟩
    obtain ⟨a, ha, he⟩ := step
    rw [he, mul_pow]
    rcases ih with hi | ⟨hd, hi⟩
    · exact Or.inl (Nat.mul_le_mul ha hi)
    · exact Or.inr ⟨dvd_mul_of_dvd_right hd _, (Nat.mul_le_mul ha hi).trans_eq (by ring)⟩

lemma companion_cube (c : ℕ) : c ^ 3 ≤ 2 * (c * c.totient) ^ 2 := by
  have h : c ≤ 2 * c.totient ^ 2 := by
    rcases totient_bound c with h | h <;> omega
  calc
    c ^ 3 = c ^ 2 * c := by ring
    _ ≤ c ^ 2 * (2 * c.totient ^ 2) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

lemma weight_lower (c : ℕ) : c ≤ c * c.totient := by
  rcases Nat.eq_zero_or_pos c with h | h
  · simp [h]
  · simpa using Nat.mul_le_mul_left c (Nat.totient_pos.mpr h)

lemma search_bounds {n p c : ℕ} (hp : p.Prime) (hc : 0 < c)
    (h : p * (p - 1) + c * c.totient ≤ n) :
    p ≤ (n - 2).sqrt + 1 ∧ c ≤ Nat.nthRoot 3 (2 * (n - 2) ^ 2) := by
  have hp2 := hp.two_le
  have hpp : 2 ≤ p * (p - 1) := by
    simpa using Nat.mul_le_mul hp2 (show 1 ≤ p - 1 by omega)
  have hsub : (p - 1) ^ 2 + 1 ≤ p * (p - 1) := by
    nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)]
  have hc1 := weight_lower c
  constructor
  · have hsq : p - 1 ≤ (n - 2).sqrt := Nat.le_sqrt'.mpr (by omega)
    omega
  · apply (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
    exact (companion_cube c).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))

lemma square_test {A x n : ℕ} (h : A + x ^ 2 = n) :
    A + (n - A).sqrt ^ 2 = n := by
  rw [show n - A = x ^ 2 by omega, Nat.sqrt_eq', h]

/-- A square difference gives another pair by replacing c with d*c.
The new companion is composite, so this preserves the canonical prime. -/
lemma dilate {p c n d t x : ℕ} (hc : 0 < c) (hd : 1 < d) (hdc : d ∣ c) (ht : t ≤ x)
    (hn : p * (p - 1) + c * c.totient + x ^ 2 = n)
    (he : t * (2 * x - t) = (d ^ 2 - 1) * (c * c.totient)) :
    d * c ≠ c ∧ ¬(d * c).Prime ∧
      p * (p - 1) + d * c * (d * c).totient + (x - t) ^ 2 = n := by
  have hc2 := Nat.le_of_dvd hc hdc
  have hne : c < d * c := by simpa using Nat.mul_lt_mul_of_pos_right hd hc
  refine ⟨hne.ne', by rw [Nat.prime_mul_iff]; omega, ?_⟩
  rw [totient_scale (by omega) hdc]
  have hdiff : x ^ 2 = (x - t) ^ 2 + t * (2 * x - t) := by
    have hx : x = x - t + t := by omega
    have ht' : 2 * x - t = 2 * (x - t) + t := by omega
    rw [ht']
    conv_lhs => rw [hx]
    ring
  have hd2 : d ^ 2 = d ^ 2 - 1 + 1 := by
    have : 1 ≤ d ^ 2 := by nlinarith
    omega
  rw [← hn, hdiff, he]
  calc
    _ = p * (p - 1) + d ^ 2 * (c * c.totient) + (x - t) ^ 2 := by ring
    _ = _ := by
      conv_lhs => rw [hd2]
      ring

lemma mem_pair {n p c : ℕ} (hp : p.Prime) (hc : 0 < c) (ho : c.Prime → p ≤ c)
    (he : let A := p * (p - 1) + c * c.totient
          A + (n - A).sqrt ^ 2 = n) :
    (p, c) ∈ (((Icc 2 ((n - 2).sqrt + 1)) ×ˢ (Icc 1 (Nat.nthRoot 3 (2 * (n - 2) ^ 2)))).filter
      fun q : ℕ × ℕ => q.1.Prime ∧ (q.2.Prime → q.1 ≤ q.2) ∧
        let A := q.1 * (q.1 - 1) + q.2 * q.2.totient
        A + (n - A).sqrt ^ 2 = n) := by
  obtain ⟨hp', hc'⟩ := search_bounds (n := n) hp hc (by dsimp at he; omega)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hp'⟩,
    mem_Icc.mpr ⟨hc, hc'⟩⟩, hp, ho, he⟩

/-- If both entries are prime, distinguish the smaller one. Otherwise distinguish
the only prime. Sorting the pair recovers the original coordinates. -/
lemma canonical_count (sq : H1) (n : ℕ) :
    OeisA262781.a n =
    (((Icc 2 ((n - 2).sqrt + 1)) ×ˢ (Icc 1 (Nat.nthRoot 3 (2 * (n - 2) ^ 2)))).filter
      fun q : ℕ × ℕ => q.1.Prime ∧ (q.2.Prime → q.1 ≤ q.2) ∧
        let A := q.1 * (q.1 - 1) + q.2 * q.2.totient
        A + (n - A).sqrt ^ 2 = n).card := by
  rw [sq n]
  refine card_bij' (fun q _ => if q.1.Prime then q else q.swap)
    (fun q _ => if q.1 ≤ q.2 then q else q.swap) ?_ ?_ ?_ ?_
  · rintro ⟨y, z⟩ hq
    simp only [mem_filter, mem_product, mem_Ico] at hq
    obtain ⟨⟨hy, hz⟩, hle, hp, he⟩ := hq
    dsimp only at *
    by_cases h : y.Prime
    · rw [if_pos h]
      apply mem_pair h hz.1 (fun _ => hle)
      simpa only [Nat.totient_prime h] using he
    · rw [if_neg h]
      have h' := hp.resolve_left h
      apply mem_pair h' hy.1 (fun h0 => (h h0).elim)
      simpa only [Nat.totient_prime h', add_comm (y * y.totient) (z * (z - 1))] using he
  · rintro ⟨p, c⟩ hq
    simp only [mem_filter, mem_product, mem_Icc] at hq
    obtain ⟨⟨_, hc⟩, hp, ho, he⟩ := hq
    dsimp only at *
    rw [← Nat.totient_prime hp] at he
    have ph : p ∈ Ico 1 (n + 1) := mem_Ico.mpr ⟨hp.pos, by have := weight_lower p; omega⟩
    have ch : c ∈ Ico 1 (n + 1) := mem_Ico.mpr ⟨hc.1, by have := weight_lower c; omega⟩
    by_cases h : p ≤ c
    · rw [if_pos h]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ph, ch⟩, h, Or.inl hp, he⟩
    · rw [if_neg h]
      apply mem_filter.mpr
      exact ⟨mem_product.mpr ⟨ch, ph⟩, le_of_not_ge h, Or.inr hp,
        by rw [add_comm (p * p.totient) (c * c.totient)] at he; exact he⟩
  · rintro ⟨y, z⟩ hq
    simp only [mem_filter] at hq
    obtain ⟨_, hle, hp, _⟩ := hq
    by_cases h : y.Prime
    · simp [h, hle]
    · have hz := hp.resolve_left h
      have hlt : ¬ z ≤ y := by
        intro hy
        exact h ((le_antisymm hle hy).symm ▸ hz)
      simp [h, hlt]
  · rintro ⟨p, c⟩ hq
    simp only [mem_filter] at hq
    obtain ⟨_, hp, ho, _⟩ := hq
    by_cases h : p ≤ c
    · simp [h, hp]
    · have hnp : ¬ c.Prime := fun hc => h (ho hc)
      simp [h, hnp]

/-- A successful divisor test gives two actual representations in the catalogue count. -/
lemma dilation_count (sq : H1) {n p c d t x : ℕ}
    (hp : p.Prime) (hc : 0 < c) (ho : c.Prime → p ≤ c)
    (hd : 1 < d) (hdc : d ∣ c) (ht : t ≤ x)
    (hn : p * (p - 1) + c * c.totient + x ^ 2 = n)
    (he : t * (2 * x - t) = (d ^ 2 - 1) * (c * c.totient)) :
    1 < OeisA262781.a n := by
  obtain ⟨hne, hnp, hn'⟩ := dilate hc hd hdc ht hn he
  have hdcpos := mul_pos (show 0 < d by omega) hc
  have hpair := mem_pair hp hdcpos (fun h => (hnp h).elim) (square_test hn')
  rw [canonical_count sq n]
  exact one_lt_card.mpr ⟨_, hpair, _, mem_pair hp hc ho (square_test hn),
    fun h => hne (congrArg Prod.snd h)⟩

lemma necessary (sq : H1) (tail : OMA.R_OeisA262781_conjecture_2_R1.H2) : H2 := by
  intro n hout p c hp hc ho _ _
  dsimp only
  intro he _
  by_contra h
  apply hout
  apply tail
  rw [canonical_count sq n, card_eq_one]
  refine ⟨(p, c), eq_singleton_iff_unique_mem.mpr ⟨mem_pair hp hc ho he, ?_⟩⟩
  rintro ⟨p', c'⟩ hm
  simp only [mem_filter, mem_product, mem_Icc] at hm
  obtain ⟨⟨_, hc'⟩, hp', ho', he'⟩ := hm
  by_contra hne
  exact h ⟨p', c', hne, hp', hc'.1, ho', he'⟩


theorem main : H1 → H2 → OMA.R_OeisA262781_conjecture_2_R1.H2 := by
  intro sq residual n hsingle
  change n ∈ OeisA262781.singletons
  by_contra hout
  let S := (((Icc 2 ((n - 2).sqrt + 1)) ×ˢ (Icc 1 (Nat.nthRoot 3 (2 * (n - 2) ^ 2)))).filter
      fun q : ℕ × ℕ => q.1.Prime ∧ (q.2.Prime → q.1 ≤ q.2) ∧
        let A := q.1 * (q.1 - 1) + q.2 * q.2.totient
        A + (n - A).sqrt ^ 2 = n)
  have hcard : S.card = 1 := (canonical_count sq n).symm.trans hsingle
  obtain ⟨⟨p, c⟩, hs⟩ := card_eq_one.mp hcard
  have hpc : (p, c) ∈ S := by rw [hs]; simp
  have unique : ∀ q ∈ S, q = (p, c) := fun q hq => mem_singleton.mp (hs ▸ hq)
  dsimp only [S] at hpc
  simp only [mem_filter, mem_product, mem_Icc] at hpc
  obtain ⟨⟨hpB, hcB⟩, hp, ho, he⟩ := hpc
  let x := (n - (p * (p - 1) + c * c.totient)).sqrt
  have blocked : ∀ d t : ℕ, 1 < d → d ∣ c → t ≤ x →
      t * (2 * x - t) ≠ (d ^ 2 - 1) * (c * c.totient) := by
    intro d t hd hdc ht hdiff
    have htwo := dilation_count sq (n := n) hp hcB.1 ho hd hdc ht he hdiff
    omega
  obtain ⟨p', c', hne, hp', hc', ho', he'⟩ :=
    residual n hout p c hp hcB.1 ho hpB.2 hcB.2 he blocked
  exact hne (unique _ (mem_pair hp' hc' ho' he'))

end OMA.R_OeisA262781_conjecture_2_R1_H2_R1
