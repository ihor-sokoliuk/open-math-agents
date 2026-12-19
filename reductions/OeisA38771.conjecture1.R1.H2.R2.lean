import OMAReductions.R_OeisA38771_conjecture1_R1

/-!
A prime-counting and prime-pair correlation criterion for the two endpoints.
For any shift Q, subtracting the prime pairs c,Q+c from the primes in
(Q+1,Q+X] counts the admissible composite offsets exactly. The resulting
counts can be aggregated directly or through an exponential weight.
-/

namespace OMA.R_OeisA38771_conjecture1_R1_H2_R2

open Filter Finset

/-- Translate the interval by Q. The truncated difference also covers X=0. -/
lemma shift_count (Q X : ℕ) :
    Nat.primeCounting (Q + X) - Nat.primeCounting (Q + 1) =
      ((Ioc 1 X).filter (fun c => (Q+c).Prime)).card := by
  by_cases hX : 1 ≤ X
  · rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
      ← card_sdiff_of_subset (Nat.primesLE_mono (Nat.add_le_add_left hX Q))]
    symm
    refine card_bij (fun c _ => Q+c) ?_ ?_ ?_
    · intro c hc
      obtain ⟨hc,hp⟩ := mem_filter.mp hc
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hc
      exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hp⟩,
        fun he => (by have := (Nat.mem_primesLE.mp he).1; omega)⟩
    · intro c hc d hd he
      exact Nat.add_left_cancel he
    · intro p hp
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
      obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp ha
      have hgt : Q+1 < p := by
        by_contra! hn
        exact hb (Nat.mem_primesLE.mpr ⟨hn,hpr⟩)
      have eq : Q+(p-Q) = p := by omega
      exact ⟨p-Q, mem_filter.mpr ⟨mem_Ioc.mpr (by omega),eq.symm ▸ hpr⟩,eq⟩
  · have ht := Nat.monotone_primeCounting (show Q+X ≤ Q+1 by omega)
    rw [Nat.sub_eq_zero_of_le ht, Ioc_eq_empty_of_le (by omega)]
    simp

/-- An exact count of composite offsets using only the ordinary prime
counting function and a count of pairs of primes at distance Q. -/
lemma excess_identity (Q X : ℕ) :
    Nat.primeCounting (Q+X) - Nat.primeCounting (Q+1) -
      ((Nat.primesLE X).filter (fun c => (Q+c).Prime)).card =
    ((Ioc 1 X).filter (fun c => (Q+c).Prime ∧ ¬ c.Prime)).card := by
  rw [shift_count, Nat.primesLE_eq_filter_Ioc_one]
  have split := card_filter_add_card_filter_not
    (s := (Ioc 1 X).filter (fun c => (Q+c).Prime)) Nat.Prime
  rw [filter_filter, filter_filter] at split
  rw [filter_filter]
  have heq : ((Ioc 1 X).filter (fun c => c.Prime ∧ (Q+c).Prime)) =
      ((Ioc 1 X).filter (fun c => (Q+c).Prime ∧ c.Prime)) := by
    ext c
    simp only [mem_filter, and_comm]
  rw [heq, ← split, Nat.add_sub_cancel_left]

lemma excess_pos_iff (n X : ℕ) :
    let Q := ∏ i ∈ range n, Nat.nth Nat.Prime i
    0 < Nat.primeCounting (Q+X) - Nat.primeCounting (Q+1) -
      ((Nat.primesLE X).filter (fun c => (Q+c).Prime)).card ↔
    OeisA38771.a n ≤ X := by
  intro Q
  rw [excess_identity,card_pos]
  let S : Set ℕ := {c | (c > 1 ∧ ¬ c.Prime) ∧ (Q+c).Prime}
  change _ ↔ sInf S ≤ X
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨hw,hp,hn⟩ := mem_filter.mp hc
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hw
    exact le_trans (Nat.sInf_le (s := S) (m := c) ⟨⟨hl,hn⟩,hp⟩) hu
  · intro hx
    have hne : S.Nonempty := by
      by_contra h
      apply OeisA38771.a_n_exists n
      change sInf S = 0
      rw [Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty]
    have hm : (1 < sInf S ∧ ¬ (sInf S).Prime) ∧ (Q+sInf S).Prime := Nat.sInf_mem hne
    exact ⟨sInf S,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm.1.1,hx⟩,hm.2,hm.1.2⟩⟩

/-- No endpoint convention is lost in passage to a real cutoff. -/
lemma threshold (n : ℕ) (t : ℝ) :
    let Q := ∏ i ∈ range n, Nat.nth Nat.Prime i
    let X := ⌊t * (Nat.nth Nat.Prime n : ℝ)^2⌋₊
    0 < Nat.primeCounting (Q+X) - Nat.primeCounting (Q+1) -
      ((Nat.primesLE X).filter (fun c => (Q+c).Prime)).card ↔
    (OeisA38771.a n : ℝ) / (Nat.nth Nat.Prime n : ℝ)^2 ≤ t := by
  intro Q X
  have hp : 0 < (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast (Nat.prime_nth_prime n).pos
  exact (excess_pos_iff n X).trans
    ((Nat.le_floor_iff' (OeisA38771.a_n_exists n)).trans (div_le_iff₀ (pow_pos hp 2)).symm)

/-- Integer counts have divergent sum precisely when positive infinitely often. -/
lemma excess_series (D : ℕ → ℕ) :
    ¬ Summable (fun n => (D n : ℝ)) ↔ ∃ᶠ n in atTop, 0 < D n := by
  constructor
  · intro hs h
    apply hs
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    apply summable_of_ne_finset_zero (s := range N)
    intro n hn
    have he : D n = 0 := Nat.eq_zero_of_not_pos (hN n (by simpa using hn))
    simp [he]
  · intro hf hs
    have he := hs.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨n,hp,hl⟩ := (hf.and_eventually he).exists
    exact (not_lt_of_ge (show (1 : ℝ) ≤ D n by exact_mod_cast hp)) hl

/-- For 0 < z < 1, the series of z^(n D(n)) converges exactly when
only finitely many windows have zero count. On a hit the term is at most z^n. -/
lemma weighted_series (D : ℕ → ℕ) {z : ℝ} (hz : 0 < z) (hu : z < 1) :
    Summable (fun n => z ^ (n * D n)) ↔ ∀ᶠ n in atTop, 0 < D n := by
  constructor
  · intro hs
    have he := hs.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [he] with n hn
    by_contra! h
    have h0 : D n = 0 := by omega
    simp [h0] at hn
  · intro he
    apply Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hz.le hu)
    filter_upwards [he] with n hn
    rw [Real.norm_of_nonneg (pow_nonneg hz.le _)]
    exact pow_le_pow_of_le_one hz.le hu.le (Nat.le_mul_of_pos_right n hn)

/-- A criterion for the endpoints of any nonnegative sequence described by
integer threshold counts. The boundedness argument follows @ivillar,
reductions/OeisA38771.conjecture1.R1.lean lines 51–61. The use of the three
filter characterizations follows reductions/OeisA38771.conjecture1.R1.H2.R1.lean
lines 111–146 (PR 20498). -/
lemma series_criterion (s : ℕ → ℝ) (D : ℝ → ℕ → ℕ)
    (hs : ∀ n, 0 ≤ s n) (cut : ∀ t n, 0 < D t n ↔ s n ≤ t) :
    (liminf s atTop ≤ 1 ∧ limsup s atTop = 2) ↔
      (∀ t : ℝ, 1 < t → ¬ Summable (fun n => (D t n : ℝ))) ∧
      (∀ t : ℝ, 2 < t → Summable (fun n => (1/2 : ℝ) ^ (n * D t n))) ∧
      (∀ t : ℝ, t < 2 → ¬ Summable (fun n => (1/2 : ℝ) ^ (n * D t n))) := by
  have hit (t : ℝ) : (¬ Summable (fun n => (D t n : ℝ))) ↔ ∃ᶠ n in atTop, s n ≤ t := by
    rw [excess_series]
    simp only [cut]
  have wt (t : ℝ) : Summable (fun n => (1/2 : ℝ) ^ (n * D t n)) ↔
      ∀ᶠ n in atTop, s n ≤ t := by
    rw [weighted_series (D t) (by norm_num) (by norm_num)]
    simp only [cut]
  have lb : IsBoundedUnder (· ≥ ·) atTop s :=
    ⟨0, show ∀ᶠ n : ℕ in atTop, s n ≥ 0 from Eventually.of_forall hs⟩
  constructor
  · rintro ⟨hl,hu⟩
    have ub : IsBoundedUnder (· ≤ ·) atTop s := by
      by_contra h
      have he : {a : ℝ | ∀ᶠ n in atTop, s n ≤ a} = ∅ := by
        ext a
        exact ⟨fun ha => (h ⟨a,ha⟩).elim,fun ha => ha.elim⟩
      rw [limsup_eq, he, Real.sInf_empty] at hu
      norm_num at hu
    refine ⟨?_,?_,?_⟩
    · intro t ht
      apply (hit t).mpr
      exact ((liminf_le_iff ub.isCoboundedUnder_ge lb).mp hl t ht).mono
        (fun _ h => h.le)
    · intro t ht
      apply (wt t).mpr
      exact ((limsup_le_iff lb.isCoboundedUnder_le ub).mp hu.le t ht).mono
        (fun _ h => h.le)
    · intro t ht ht'
      have hh := (le_limsup_iff lb.isCoboundedUnder_le ub).mp hu.ge t ht
      obtain ⟨n, hgt, hle⟩ := (hh.and_eventually ((wt t).mp ht')).exists
      exact (not_lt_of_ge hle) hgt
  · rintro ⟨hl,hu,hg⟩
    have ub : IsBoundedUnder (· ≤ ·) atTop s :=
      ⟨3, (wt 3).mp (hu 3 (by norm_num))⟩
    refine ⟨(liminf_le_iff ub.isCoboundedUnder_ge lb).mpr ?_, le_antisymm
      ((limsup_le_iff lb.isCoboundedUnder_le ub).mpr ?_)
      ((le_limsup_iff lb.isCoboundedUnder_le ub).mpr ?_)⟩
    · intro t ht
      exact ((hit ((1+t)/2)).mp (hl _ (by linarith))).mono (fun _ h => h.trans_lt (by linarith))
    · intro t ht
      exact ((wt ((2+t)/2)).mp (hu _ (by linarith))).mono (fun _ h => h.trans_lt (by linarith))
    · intro t ht h
      exact hg t ht ((wt t).mpr (h.mono (fun _ hn => le_of_not_gt hn)))

/-- Divergent total excess just above one. -/
def H1 : Prop := ∀ t : ℝ, 1 < t →
  let D (n : ℕ) :=
    let Q := ∏ i ∈ range n, Nat.nth Nat.Prime i
    let X := ⌊t * (Nat.nth Nat.Prime n : ℝ)^2⌋₊
    Nat.primeCounting (Q+X) - Nat.primeCounting (Q+1) -
      ((Nat.primesLE X).filter (fun c => (Q+c).Prime)).card
  ¬ Summable (fun n => (D n : ℝ))

/-- Summable exponential weight above two. -/
def H2 : Prop := ∀ t : ℝ, 2 < t →
  let D (n : ℕ) :=
    let Q := ∏ i ∈ range n, Nat.nth Nat.Prime i
    let X := ⌊t * (Nat.nth Nat.Prime n : ℝ)^2⌋₊
    Nat.primeCounting (Q+X) - Nat.primeCounting (Q+1) -
      ((Nat.primesLE X).filter (fun c => (Q+c).Prime)).card
  Summable (fun n => (1/2 : ℝ) ^ (n * D n))

/-- Divergent exponential weight below two. -/
def H3 : Prop := ∀ t : ℝ, t < 2 →
  let D (n : ℕ) :=
    let Q := ∏ i ∈ range n, Nat.nth Nat.Prime i
    let X := ⌊t * (Nat.nth Nat.Prime n : ℝ)^2⌋₊
    Nat.primeCounting (Q+X) - Nat.primeCounting (Q+1) -
      ((Nat.primesLE X).filter (fun c => (Q+c).Prime)).card
  ¬ Summable (fun n => (1/2 : ℝ) ^ (n * D n))

theorem main : H1 → H2 → H3 → OMA.R_OeisA38771_conjecture1_R1.H2 := by
  intro h₁ h₂ h₃
  let s (n : ℕ) := (OeisA38771.a n : ℝ) / (Nat.nth Nat.Prime n : ℝ)^2
  let D (t : ℝ) (n : ℕ) :=
    let Q := ∏ i ∈ range n, Nat.nth Nat.Prime i
    let X := ⌊t * (Nat.nth Nat.Prime n : ℝ)^2⌋₊
    Nat.primeCounting (Q+X) - Nat.primeCounting (Q+1) -
      ((Nat.primesLE X).filter (fun c => (Q+c).Prime)).card
  have hn : ∀ n, 0 ≤ s n := fun n => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  exact (series_criterion s D hn (fun t n => threshold n t)).mpr ⟨h₁,h₂,h₃⟩

end OMA.R_OeisA38771_conjecture1_R1_H2_R2
