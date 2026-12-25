import OMAReductions.R_Erdos359_erdos_359_parts_i_R2

-- Credit: @ihor-sokoliuk

/-!
A collision criterion for the Andrews asymptotic in
reductions/Erdos359.erdos_359.parts.i.R2.lean.
Use only terms indexed strictly below k. At an external cutoff N the
alternating sum counts distinct proper interval sums. Intersections
record all collisions between different lengths. The complementary
count is at most k exactly when N is below the next greedy term.
-/

namespace OMA.R_Erdos359_erdos_359_parts_i_R2_H2_R1

open Erdos359 Filter Finset Asymptotics

/-- Greedy selection is exactly avoidance of all proper consecutive sums. -/
def H1 : Prop := ∀ A : ℕ → ℕ, IsGoodFor A 1 → ∀ m : ℕ, 0 < m →
    ((∃ i, A i = m) ↔ ¬ ∃ a b : ℕ, a < b ∧ m = ∑ i ∈ Icc a b, A i)

/-- The open two-sided collision test at fixed multiples of the predicted
scale. Every summand uses indices from 0 through k−1 only. -/
def H2 : Prop := ∀ A : ℕ → ℕ, IsGoodFor A 1 → ∀ c : ℝ, 0 < c → c ≠ 1 →
    ∀ᶠ k : ℕ in atTop,
    let N := ⌊c * ((k : ℝ) * (k : ℝ).log / (k : ℝ).log.log)⌋₊
    let L := (Icc 2 k).filter (fun l => l*(l+1) ≤ 2*N)
    let S := fun l => ((range (k+1-l)).image
      (fun a => ∑ j ∈ range l, A (a+j))).filter (· ≤ N)
    ((N : ℤ) - (∑ t : L.powerset.filter (·.Nonempty),
      (-1 : ℤ) ^ (t.val.card + 1) * ((t.val.inf' (mem_filter.mp t.property).2 S).card : ℤ)) ≤ k ↔ c < 1)

theorem term_pos {A : ℕ → ℕ} (h : IsGoodFor A 1) (i : ℕ) : 0 < A i := by
  have := h.2.1.monotone (Nat.zero_le i)
  rw [h.1] at this
  exact this

theorem endpoint_lt {A : ℕ → ℕ} (h : IsGoodFor A 1) {a b : ℕ} (hab : a < b) :
    A b < ∑ i ∈ Icc a b, A i := by
  have sub : ({a,b} : Finset ℕ) ⊆ Icc a b := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    exact mem_Icc.mpr (by omega)
  have le := sum_le_sum_of_subset_of_nonneg (f := A) sub (by intros; omega)
  rw [sum_pair hab.ne] at le
  exact (Nat.lt_add_of_pos_left (term_pos h a)).trans_le le

/-- There is at most one representation for each fixed positive length. -/
theorem strict_start {A : ℕ → ℕ} (h : StrictMono A) {l : ℕ} (hl : 0 < l) :
    StrictMono (fun a => ∑ j ∈ range l, A (a+j)) := by
  intro a b hab
  exact sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hl.ne')
    (fun j _ => h (Nat.add_lt_add_right hab j))

theorem triangular {A : ℕ → ℕ} (h : IsGoodFor A 1) (a l : ℕ) :
    l*(l+1) ≤ 2 * ∑ j ∈ range l, A (a+j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hb : l+1 ≤ A (a+l) := by
      have lower (i : ℕ) : i+1 ≤ A i := by
        induction i with
        | zero => rw [h.1]
        | succ i hi => exact Nat.succ_le_of_lt (hi.trans_lt (h.2.1 (Nat.lt_succ_self i)))
      have := lower (a+l)
      omega
    rw [sum_range_succ]
    nlinarith

theorem shift (A : ℕ → ℕ) (a b : ℕ) :
    (∑ i ∈ Icc a b, A i) = ∑ j ∈ range (b+1-a), A (a+j) := by
  rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  rfl

/-- The truncated union detects exactly the proper sums through N whose
endpoint occurs strictly before index k. -/
theorem covered {A : ℕ → ℕ} (h : IsGoodFor A 1) {k N : ℕ} :
    let L := (Icc 2 k).filter (fun l => l*(l+1) ≤ 2*N)
    let S := fun l => ((range (k+1-l)).image
      (fun a => ∑ j ∈ range l, A (a+j))).filter (· ≤ N)
    ∀ m : ℕ, m ∈ L.biUnion S ↔
      m ≤ N ∧ ∃ a b : ℕ, a < b ∧ b < k ∧ m = ∑ i ∈ Icc a b, A i := by
  intro L S m
  constructor
  · intro hm
    obtain ⟨l, hl, hs⟩ := mem_biUnion.mp hm
    obtain ⟨hl2, hlk⟩ := mem_Icc.mp (mem_filter.mp hl).1
    obtain ⟨ha, hle⟩ := mem_filter.mp hs
    obtain ⟨a, ha, he⟩ := mem_image.mp ha
    have := mem_range.mp ha
    refine ⟨hle, a, a+l-1, by omega, by omega, ?_⟩
    rw [shift, show a+l-1+1-a = l by omega]
    exact he.symm
  · rintro ⟨hle, a, b, hab, hbk, he⟩
    rw [shift] at he
    have bound := triangular h a (b+1-a)
    exact mem_biUnion.mpr ⟨b+1-a,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩,
      mem_filter.mpr ⟨mem_image.mpr ⟨a, mem_range.mpr (by omega), he.symm⟩, hle⟩⟩

/-- A signed collision count using the first k terms. It detects the
threshold at A k, where it equals k+1 exactly. -/
theorem collision_threshold (greedy : H1) {A : ℕ → ℕ} (h : IsGoodFor A 1) (k N : ℕ) :
    let L := (Icc 2 k).filter (fun l => l*(l+1) ≤ 2*N)
    let S := fun l => ((range (k+1-l)).image
      (fun a => ∑ j ∈ range l, A (a+j))).filter (· ≤ N)
    let C := (N : ℤ) - (∑ t : L.powerset.filter (·.Nonempty),
      (-1 : ℤ) ^ (t.val.card + 1) * ((t.val.inf' (mem_filter.mp t.property).2 S).card : ℤ))
    (C ≤ k ↔ N < A k) ∧ (N = A k → C = (k : ℤ) + 1) := by
  intro L S C
  let U := L.biUnion S
  let V := Icc 1 N \ U
  have memU := covered h (k := k) (N := N)
  have sub : U ⊆ Icc 1 N := by
    intro m hm
    obtain ⟨hle, a, b, hab, _, he⟩ := (memU m).mp hm
    exact mem_Icc.mpr ⟨by have := endpoint_lt h hab; omega, hle⟩
  have count : C = (V.card : ℤ) := by
    have ie := inclusion_exclusion_card_biUnion L S
    dsimp only [C]
    rw [← ie]
    have hc : V.card + U.card = N := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_sdiff_add_card_eq_card sub
    change (N : ℤ) - (U.card : ℤ) = _
    omega
  have selected (i : ℕ) (hi : A i ≤ N) : A i ∈ V := by
    refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨term_pos h i, hi⟩, ?_⟩
    intro hin
    obtain ⟨_, a, b, hab, _, he⟩ := (memU _).mp hin
    exact (greedy A h _ (term_pos h i)).mp ⟨i, rfl⟩ ⟨a, b, hab, he⟩
  have lower (hk : A k ≤ N) : k+1 ≤ V.card := by
    have hsub : (range (k+1)).image A ⊆ V := by
      intro m hm
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
      exact selected _ ((h.2.1.monotone (Nat.le_of_lt_succ (mem_range.mp hi))).trans hk)
    simpa only [card_image_of_injective _ h.2.1.injective, card_range] using card_le_card hsub
  have hit (hk : N ≤ A k) (m : ℕ) (hm : m ∈ V) : ∃ i, A i = m := by
    obtain ⟨hin, hout⟩ := mem_sdiff.mp hm
    obtain ⟨hp, hle⟩ := mem_Icc.mp hin
    apply (greedy A h m hp).mpr
    rintro ⟨a, b, hab, he⟩
    have hbk : b < k := h.2.1.lt_iff_lt.mp ((endpoint_lt h hab).trans_le
      (he.symm.le.trans (hle.trans hk)))
    exact hout ((memU m).mpr ⟨hle, a, b, hab, hbk, he⟩)
  have upper (hk : N ≤ A k) (j : ℕ) (hj : N < A j) : V.card ≤ j := by
    have hsub : V ⊆ (range j).image A := by
      intro m hm
      obtain ⟨i, hi⟩ := hit hk m hm
      have hle := (mem_Icc.mp (mem_sdiff.mp hm).1).2
      exact mem_image.mpr ⟨i, mem_range.mpr (h.2.1.lt_iff_lt.mp
        (hi.le.trans_lt (hle.trans_lt hj))), hi⟩
    simpa only [card_range] using (card_le_card hsub).trans card_image_le
  rw [count]
  constructor
  · constructor
    · intro hle
      by_contra! hge
      have := lower hge
      omega
    · intro hlt
      exact_mod_cast upper hlt.le k hlt
  · intro heq
    have h1 := lower heq.ge
    have h2 := upper heq.le (k+1) (heq.le.trans_lt (h.2.1 (Nat.lt_succ_self k)))
    omega

/-- Detect an asymptotic by fixed multiples of the predicted scale. -/
theorem scaled_cutoff (A : ℕ → ℕ) (f : ℕ → ℝ) (hf : ∀ᶠ k in atTop, 0 < f k) :
    ((fun k => (A k : ℝ)) ~[atTop] f) ↔
      ∀ c : ℝ, 0 < c → c ≠ 1 → ∀ᶠ k in atTop, (⌊c * f k⌋₊ < A k ↔ c < 1) := by
  rw [isEquivalent_iff_tendsto_one (hf.mono fun _ hk => hk.ne')]
  let u := fun k => (A k : ℝ) / f k
  have cut (c : ℝ) (hc : 0 < c) (k : ℕ) (hk : 0 < f k) :
      ⌊c * f k⌋₊ < A k ↔ c < u k := by
    dsimp only [u]
    rw [Nat.floor_lt (mul_pos hc hk).le, lt_div_iff₀ hk]
  change Tendsto u atTop (nhds 1) ↔ _
  rw [tendsto_order]
  constructor
  · rintro ⟨lo, hi⟩ c hc hne
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [hf, lo c h] with k hk hu
      exact (cut c hc k hk).trans (iff_of_true hu h)
    · filter_upwards [hf, hi c h] with k hk hu
      exact (cut c hc k hk).trans (iff_of_false (not_lt_of_ge hu.le) (not_lt_of_ge h.le))
  · intro h
    constructor
    · intro c hc
      let b := (max c 0 + 1) / 2
      have hb : 0 < b := by dsimp [b]; linarith [le_max_right c (0 : ℝ)]
      have hl : c < b := by dsimp [b]; linarith [le_max_left c (0 : ℝ)]
      have hu : b < 1 := by dsimp [b]; linarith [max_lt hc zero_lt_one]
      filter_upwards [hf, h b hb hu.ne] with k hk ht
      exact hl.trans ((cut b hb k hk).mp (ht.mpr hu))
    · intro c hc
      let b := (c + 1) / 2
      have hb : 1 < b := by dsimp [b]; linarith
      have hbc : b < c := by dsimp [b]; linarith
      have hp := zero_lt_one.trans hb
      filter_upwards [hf, h b hp hb.ne'] with k hk ht
      exact lt_of_le_of_lt (le_of_not_gt fun hlt =>
        (not_lt_of_ge hb.le) (ht.mp ((cut b hp k hk).mpr hlt))) hbc

theorem equivalent (greedy : H1) : H2 ↔ OMA.R_Erdos359_erdos_359_parts_i_R2.H2 := by
  let f : ℕ → ℝ := fun k => ((k : ℝ) * (k : ℝ).log / (k : ℝ).log.log)
  have hf : ∀ᶠ k in atTop, 0 < f k := by
    have hx : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hl := Real.tendsto_log_atTop.comp hx
    filter_upwards [hx.eventually (eventually_gt_atTop 0),
      hl.eventually (eventually_gt_atTop 1)] with k hk hlog
    change 0 < (k : ℝ) at hk
    change 1 < (k : ℝ).log at hlog
    exact div_pos (mul_pos hk (zero_lt_one.trans hlog)) (Real.log_pos hlog)
  constructor
  · intro h A ha
    apply (scaled_cutoff A f hf).mpr
    intro c hc hne
    filter_upwards [h A ha c hc hne] with k hk
    exact (collision_threshold greedy ha k ⌊c * f k⌋₊).1.symm.trans hk
  · intro h A ha c hc hne
    filter_upwards [(scaled_cutoff A f hf).mp (h A ha) c hc hne] with k hk
    exact (collision_threshold greedy ha k ⌊c * f k⌋₊).1.trans hk

theorem main : H1 → H2 → OMA.R_Erdos359_erdos_359_parts_i_R2.H2 :=
  fun greedy => (equivalent greedy).mp

end OMA.R_Erdos359_erdos_359_parts_i_R2_H2_R1
