import OMAReductions.R_Erdos30_erdos_30_R1_H2_R2

/-!
# Local differences of a Sidon set in index order

Use the first m gaps of the ordered indices, with m the integer square
root of the number k of marks. The classical triangular baseline for
M positive differences leaves two nonnegative terms. One comes from
the ends of the ordered list. The other measures gaps and outliers
around M in the set of local differences.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_Erdos30_erdos_30_R1_H2_R2_H1_R2

open Finset

/-- The open joint saving is needed only when the missing-count
bound falls short. All three terms on the left count naturals. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (A : Finset ℕ) (a : ℕ → ℕ), IsSidon (A : Set ℕ) → K ≤ A.card →
    StrictMonoOn a (Set.Iio A.card) → (∀ i < A.card, a i ∈ A) →
    let k := A.card
    let m := Nat.sqrt k
    let P : Finset (Σ _ : ℕ, ℕ) := (Icc 1 m).sigma fun d => range (k - d)
    let D := P.image fun p => a (p.1 + p.2) - a p.2
    let M := ∑ d ∈ Icc 1 m, (k - d)
    let T := Icc 1 M
    let E := (∑ x ∈ D \ T, (x - M)) + ∑ x ∈ T \ D, (M - x)
    let L := ∑ d ∈ Icc 1 m, ∑ i ∈ range d,
      ((a i - a 0) + (a (k - 1) - a (k - d + i)))
    let B := (m : ℝ) * (m + 1 : ℝ) * ((k : ℝ) ^ 2 - (k : ℝ) ^ ((3 : ℝ) / 2))
    ((M * (M + 1) + 2 * (L + (T \ D).card ^ 2) : ℕ) : ℝ) < B →
    B ≤ ((M * (M + 1) + 2 * (L + E) : ℕ) : ℝ)

/-- Exact excess over the triangular baseline and a bound from
the number of missing integers alone. -/
def H2 : Prop :=
  ∀ D : Finset ℕ, 0 ∉ D →
    let M := D.card
    let T := Icc 1 M
    let E := (∑ x ∈ D \ T, (x - M)) + ∑ x ∈ T \ D, (M - x)
    2 * (∑ x ∈ D, x) = M * (M + 1) + 2 * E ∧ (T \ D).card ^ 2 ≤ E

theorem triangular (m : ℕ) : 2 * (∑ d ∈ Icc 1 m, d) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, sum_insert (by simp)]
    linarith

theorem pair_count (k m : ℕ) (hm : m ≤ k) :
    2 * (∑ d ∈ Icc 1 m, (k - d)) + m * (m + 1) = 2 * (m * k) := by
  rw [← triangular m, ← mul_add, ← sum_add_distrib]
  have he : (∑ _d ∈ Icc 1 m, k) = m * k := by simp
  rw [← he]
  exact congrArg (fun x : ℕ => 2 * x)
    (sum_congr rfl fun d hd => Nat.sub_add_cancel ((mem_Icc.mp hd).2.trans hm))

/-- Summing at a fixed index gap cancels the middle marks. -/
theorem one_gap (a : ℕ → ℕ) (k d : ℕ) (h : StrictMonoOn a (Set.Iio k)) (hd : d ≤ k) :
    (∑ i ∈ range (k - d), (a (d + i) - a i)) +
    (∑ i ∈ range d, ((a i - a 0) + (a (k - 1) - a (k - d + i)))) =
    d * (a (k - 1) - a 0) := by
  have hle (i j : ℕ) (hij : i ≤ j) (hj : j < k) : a i ≤ a j :=
    h.monotoneOn (hij.trans_lt hj) hj hij
  have hs : (∑ i ∈ range (k - d), (a (d + i) - a i)) + (∑ i ∈ range (k - d), a i) =
      ∑ i ∈ range (k - d), a (d + i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => Nat.sub_add_cancel ?_
    have := mem_range.mp hi
    exact hle _ _ (by omega) (by omega)
  have he : (∑ i ∈ range d, ((a i - a 0) + (a (k - 1) - a (k - d + i)))) +
      (∑ i ∈ range d, a (k - d + i)) = d * (a (k - 1) - a 0) + ∑ i ∈ range d, a i := by
    have hw : d * (a (k - 1) - a 0) = ∑ _i ∈ range d, (a (k - 1) - a 0) := by simp
    rw [hw, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    have h1 := hle 0 i (by omega) (by omega)
    have h2 := hle (k - d + i) (k - 1) (by omega) (by omega)
    have h3 := hle 0 (k - 1) (by omega) (by omega)
    omega
  have h1 := sum_range_add a d (k - d)
  have h2 := sum_range_add a (k - d) d
  rw [Nat.add_sub_of_le hd] at h1
  rw [Nat.sub_add_cancel hd] at h2
  omega

theorem diameter_identity (hc : H2) (A : Finset ℕ) (a : ℕ → ℕ)
    (hA : IsSidon (A : Set ℕ)) (h : StrictMonoOn a (Set.Iio A.card))
    (ha : ∀ i < A.card, a i ∈ A) :
    let k := A.card
    let m := Nat.sqrt k
    let P : Finset (Σ _ : ℕ, ℕ) := (Icc 1 m).sigma fun d => range (k - d)
    let D := P.image fun p => a (p.1 + p.2) - a p.2
    let M := ∑ d ∈ Icc 1 m, (k - d)
    let T := Icc 1 M
    let E := (∑ x ∈ D \ T, (x - M)) + ∑ x ∈ T \ D, (M - x)
    let L := ∑ d ∈ Icc 1 m, ∑ i ∈ range d,
      ((a i - a 0) + (a (k - 1) - a (k - d + i)))
    D.card = M ∧ (T \ D).card ^ 2 ≤ E ∧
    m * (m + 1) * (a (k - 1) - a 0) = M * (M + 1) + 2 * (L + E) := by
  intro k m P D M T E L
  let f := fun p : (Σ _ : ℕ, ℕ) => a (p.1 + p.2) - a p.2
  have spec (p : Σ _ : ℕ, ℕ) (hp : p ∈ P) :
      p.2 < k ∧ p.1 + p.2 < k ∧ a p.2 < a (p.1 + p.2) := by
    obtain ⟨hd, hi⟩ := mem_sigma.mp hp
    have := (mem_Icc.mp hd).1
    have := mem_range.mp hi
    have h1 : p.2 < k := by omega
    have h2 : p.1 + p.2 < k := by omega
    exact ⟨h1, h2, h h1 h2 (by omega)⟩
  have hinj : Set.InjOn f P := by
    intro p hp q hq he
    obtain ⟨hi, hj, hpq⟩ := spec p hp
    obtain ⟨hi', hj', hpq'⟩ := spec q hq
    have hsid := Finset.IsSidon.eq_of_tsub hA (ha _ hj) (ha _ hi)
      (ha _ hj') (ha _ hi') hpq hpq' he
    have hsum := h.injOn hj hj' hsid.1
    have hidx := h.injOn hi hi' hsid.2
    exact Sigma.ext (by omega) (heq_of_eq hidx)
  have hD : D.card = M := by
    change (P.image f).card = M
    rw [card_image_of_injOn hinj]
    simp only [P, M, card_sigma, card_range]
  have hn : 0 ∉ D := by
    intro hz
    obtain ⟨p, hp, he⟩ := mem_image.mp hz
    exact (Nat.sub_pos_of_lt (spec p hp).2.2).ne' he
  have hd := hc D hn
  dsimp only at hd
  rw [hD] at hd
  refine ⟨hD, hd.2, ?_⟩
  have hh : (∑ x ∈ D, x) + L = (∑ d ∈ Icc 1 m, d) * (a (k - 1) - a 0) := by
    change (∑ x ∈ P.image f, x) + L = _
    rw [sum_image hinj, sum_sigma]
    dsimp only [L, f]
    rw [← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun d hmem => one_gap a k d h ?_
    exact (mem_Icc.mp hmem).2.trans (Nat.sqrt_le_self k)
  have he : 2 * (∑ x ∈ D, x) = M * (M + 1) + 2 * E := hd.1
  rw [← triangular, mul_assoc, ← hh]
  omega

theorem saving_iff {m d M L E H : ℕ} (z : ℝ) (hm : 0 < m)
    (hh : H ^ 2 ≤ E) (he : m * (m + 1) * d = M * (M + 1) + 2 * (L + E)) :
    (((M * (M + 1) + 2 * (L + H ^ 2) : ℕ) : ℝ) < (m : ℝ) * (m + 1 : ℝ) * z →
      (m : ℝ) * (m + 1 : ℝ) * z ≤ ((M * (M + 1) + 2 * (L + E) : ℕ) : ℝ)) ↔
      z ≤ (d : ℝ) := by
  have hpos : 0 < (m : ℝ) * (m + 1 : ℝ) := by positivity
  have hfull : ((M * (M + 1) + 2 * (L + E) : ℕ) : ℝ) =
      (m : ℝ) * (m + 1 : ℝ) * (d : ℝ) := by rw [← he]; simp
  constructor
  · intro h
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [← hfull]
    apply le_of_not_gt
    intro ht
    have hle : ((M * (M + 1) + 2 * (L + H ^ 2) : ℕ) : ℝ) ≤
        ((M * (M + 1) + 2 * (L + E) : ℕ) : ℝ) := by
      exact_mod_cast (show M * (M + 1) + 2 * (L + H ^ 2) ≤ M * (M + 1) + 2 * (L + E) by omega)
    exact ht.not_ge (h (hle.trans_lt ht))
  · intro hz _
    rw [hfull]
    exact mul_le_mul_of_nonneg_left hz hpos.le

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H2_R2.H1 := by
  rintro ⟨K, hK⟩ hc
  refine ⟨K + 1, fun A hA hcard => ?_⟩
  let a := fun i : ℕ => if hi : i < A.card then A.orderEmbOfFin rfl ⟨i, hi⟩ else 0
  have ha (i : ℕ) (hi : i < A.card) : a i ∈ A := by
    dsimp only [a]
    rw [dif_pos hi]
    exact A.orderEmbOfFin_mem rfl _
  have h : StrictMonoOn a (Set.Iio A.card) := by
    intro i hi j hj hij
    dsimp only [a]
    rw [dif_pos (show i < A.card from hi), dif_pos (show j < A.card from hj)]
    exact (A.orderEmbOfFin rfl).strictMono (show (⟨i, hi⟩ : Fin A.card) < ⟨j, hj⟩ from hij)
  have hk : 0 < A.card := by omega
  have hl : A.card - 1 < A.card := by omega
  refine ⟨a 0, ha 0 hk, a (A.card - 1), ha _ hl, ?_⟩
  have hle : a 0 ≤ a (A.card - 1) := h.monotoneOn hk hl (Nat.zero_le _)
  rw [← Nat.cast_sub hle]
  obtain ⟨_, hh, he⟩ := diameter_identity hc A a hA h ha
  exact (saving_iff _ (Nat.sqrt_pos.mpr hk) hh he).mp (hK A a hA (by omega) h ha)

theorem converse (hp : OMA.R_Erdos30_erdos_30_R1_H2_R2.H1) (hc : H2) : H1 := by
  obtain ⟨K, hK⟩ := hp
  refine ⟨K + 1, fun A a hA hcard h ha => ?_⟩
  have hk : 0 < A.card := by omega
  have hl : A.card - 1 < A.card := by omega
  have hr : (range A.card).image a = A := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i hi => ha i (mem_range.mp hi)
    · rw [card_image_of_injOn, card_range]
      exact fun _ hi _ hj he => h.injOn (mem_range.mp hi) (mem_range.mp hj) he
  obtain ⟨x, hx, y, hy, hxy⟩ := hK A hA (by omega)
  rw [← hr] at hx hy
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  have h1 := h.monotoneOn (show 0 ∈ Set.Iio A.card from hk) (mem_range.mp hi) (Nat.zero_le _)
  have hj' := mem_range.mp hj
  have h2 := h.monotoneOn hj' hl (by omega)
  obtain ⟨_, hh, he⟩ := diameter_identity hc A a hA h ha
  apply (saving_iff _ (Nat.sqrt_pos.mpr hk) hh he).mpr
  rw [Nat.cast_sub (h.monotoneOn hk hl (Nat.zero_le _))]
  exact hxy.trans (sub_le_sub (Nat.cast_le.mpr h2) (Nat.cast_le.mpr h1))

end OMA.R_Erdos30_erdos_30_R1_H2_R2_H1_R2

