import OMAReductions.R_mo_61091_R1_H2_R1
import Mathlib

/-!
# From amplified fractional bounds to finite square tests with quotas

Credit: @ihor-sokoliuk
Source: https://mathoverflow.net/questions/61091
Parent: https://github.com/lefttosolve2/open-math-agents/pull/266138

Normalize the squared weights on disjoint expanding blocks. Even after
amplifying the resulting distributions by (i+1)², their sum over any
finite collection obeys the original weighted square bound.

The remaining selection problem allows new words in the support. One
representative from each prescribed block could force commuting labels
if the blocks lie in different direct factors. The finite quotas are
chosen before the tests, so the selected labels cannot all escape.
-/

namespace OMA.R_mo_61091_R1_H2_R1_H1_R1

open scoped Pointwise

/-- Simultaneous finite selection, with word alphabets, radii and a
bound fixed independently of the size and location of the tests. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G],
    (∃ A : Finset G, Infinite (Subgroup.closure (A : Set G))) →
    ∀ w : G → ENNReal, (∀ n : ℕ, {g | 1 ≤ (n : ENNReal) * w g}.Finite) →
    ∀ K : ENNReal, K < ⊤ →
    (∀ F : Finset G, (∑ s ∈ F, ∑ t ∈ F, w (s⁻¹ * t)) ≤ (F.card : ENNReal) * K) →
    (∃ (B : ℕ → Finset G) (p : ℕ → G → ENNReal),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ i : ℕ, (∑ g ∈ B i, p i g) = 1 ∧
        (∀ g ∈ B i, (i + 1 : ℕ) * w g < 1 ∧
          ((i + 1 : ℕ) : ENNReal) ^ 2 * p i g ≤ w g) ∧
        ∀ F U : Finset G, F ⊆ U → (∀ s ∈ F, ∀ g ∈ B i, s * g ∈ U) →
            (F.card : ENNReal) * ((i + 1 : ℕ) : ENNReal) ^ 2 ≤ (U.card : ENNReal) * K) ∧
      ∀ (I : Finset ℕ) (F : Finset G),
        (∑ s ∈ F, ∑ t ∈ F, ∑ i ∈ I,
          ((i + 1 : ℕ) : ENNReal) ^ 2 *
            (B i : Set G).indicator (p i) (s⁻¹ * t)) ≤ (F.card : ENNReal) * K) →
    ∃ (A : ℕ → Finset G) (R : ℕ → ℕ) (L : ENNReal), L < ⊤ ∧
      (∀ i, ∀ g ∈ A i, 0 < w g) ∧
      let C (i : ℕ) := (insert 1 (A i ∪ (A i).image (fun g => g⁻¹))) ^ R i
      ∀ (m : ℕ) (U : Finset G), ∃ T : Finset G,
        T ⊆ (Finset.range (m + 1)).biUnion C ∧
        (∀ i ≤ m, i ≤ (C i ∩ T).card) ∧
        ∀ F : Finset G, F ⊆ U →
          (∑ s ∈ F, ∑ t ∈ F, (T : Set G).indicator (fun _ => (1 : ENNReal)) (s⁻¹ * t)) ≤
            (F.card : ENNReal) * L

/-- Compactness for finite tests with quotas. C is fixed, and the
finite solutions need not be nested or consistent. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (C : ℕ → Finset G) (L : ENNReal),
    (∀ (m : ℕ) (U : Finset G), ∃ T : Finset G,
      (∀ i ≤ m, i ≤ (C i ∩ T).card) ∧
      ∀ F : Finset G, F ⊆ U →
          (∑ s ∈ F, ∑ t ∈ F, (T : Set G).indicator (fun _ => (1 : ENNReal)) (s⁻¹ * t)) ≤
            (F.card : ENNReal) * L) →
    ∃ S : Set G, S.Infinite ∧ ∀ F : Finset G,
      (∑ s ∈ F, ∑ t ∈ F, S.indicator (fun _ => (1 : ENNReal)) (s⁻¹ * t)) ≤
        (F.card : ENNReal) * L

/-- Any family of finite choices that can avoid a given finite set
can be realized along a sequence of pairwise disjoint blocks. -/
lemma disjoint_blocks {G : Type} [DecidableEq G] (P : ℕ → Finset G → Prop)
    (h : ∀ i D, ∃ B, Disjoint D B ∧ P i B) :
    ∃ B : ℕ → Finset G, Pairwise (fun i j => Disjoint (B i) (B j)) ∧ ∀ i, P i (B i) := by
  choose pick dis good using h
  let D : ℕ → Finset G := Nat.rec ∅ (fun i S => S ∪ pick i S)
  let B (i : ℕ) := pick i (D i)
  have step (i : ℕ) : D (i+1) = D i ∪ B i := rfl
  have mono : Monotone D := monotone_nat_of_le_succ fun i => by
    rw [step]
    exact Finset.subset_union_left
  have ordered {i j : ℕ} (hij : i < j) : Disjoint (B i) (B j) := by
    have sub : B i ⊆ D (i+1) := by rw [step]; exact Finset.subset_union_right
    exact (dis j (D j)).mono_left (sub.trans (mono hij))
  refine ⟨B, ?_, fun i => good i (D i)⟩
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ordered lt
  exact (ordered gt).symm

/-- Normalization preserves a factor n² of pointwise domination.
Every denominator is positive and finite. -/
lemma normalize {G : Type} (w : G → ENNReal) (B : Finset G) (n : ℕ)
    (hn : 0 < n) (small : ∀ g ∈ B, (n : ENNReal) * w g < 1)
    (large : (n : ENNReal) < ∑ g ∈ B, w g ^ 2) :
    ∃ p : G → ENNReal, (∑ g ∈ B, p g) = 1 ∧
      ∀ g ∈ B, (n : ENNReal) ^ 2 * p g ≤ w g := by
  let Z := ∑ g ∈ B, w g ^ 2
  have hn0 : (n : ENNReal) ≠ 0 := by exact_mod_cast hn.ne'
  have hz : Z ≠ 0 := (lt_of_le_of_lt bot_le large).ne'
  have hfinite : Z ≠ ⊤ := by
    apply ENNReal.sum_ne_top.mpr
    intro g hg
    apply ENNReal.pow_ne_top
    intro he
    have h := small g hg
    rw [he, ENNReal.mul_top hn0] at h
    exact not_top_lt h
  refine ⟨fun g => w g ^ 2 / Z, ?_, ?_⟩
  · simp only [ENNReal.div_eq_inv_mul, ← Finset.mul_sum]
    exact (ENNReal.div_eq_inv_mul (a := Z) (b := Z)).symm.trans (ENNReal.div_self hz hfinite)
  intro g hg
  rw [mul_comm, ← ENNReal.mul_div_right_comm]
  apply (ENNReal.div_le_iff hz hfinite).mpr
  calc
    _ = w g * ((n : ENNReal) * w g) * n := by ring
    _ ≤ w g * 1 * n := by gcongr; exact (small g hg).le
    _ ≤ w g * Z := by rw [mul_one]; exact mul_le_mul_of_nonneg_left large.le bot_le

/-- A label contributes in at most one block, so summing the amplified
probability kernels over arbitrary finite subsets costs no extra factor. -/
lemma amplified {G : Type} [Group G] (w : G → ENNReal) (K : ENNReal)
    (hw : (∀ F : Finset G, (∑ s ∈ F, ∑ t ∈ F, w (s⁻¹ * t)) ≤ (F.card : ENNReal) * K))
    (B : ℕ → Finset G) (p : ℕ → G → ENNReal)
    (dis : Pairwise fun i j => Disjoint (B i) (B j))
    (dom : ∀ i, ∀ g ∈ B i, ((i + 1 : ℕ) : ENNReal) ^ 2 * p i g ≤ w g)
    (I : Finset ℕ) (F : Finset G) :
    (∑ s ∈ F, ∑ t ∈ F, ∑ i ∈ I,
      ((i + 1 : ℕ) : ENNReal) ^ 2 *
        (B i : Set G).indicator (p i) (s⁻¹ * t)) ≤ (F.card : ENNReal) * K := by
  classical
  refine le_trans ?_ (hw F)
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
  by_cases h : ∃ i ∈ I, s⁻¹ * t ∈ B i
  · obtain ⟨i, hi, hg⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hg)]
      exact dom i _ hg
    intro j _ hji
    have hn : s⁻¹ * t ∉ (B j : Set G) :=
      Finset.disjoint_left.mp (dis hji.symm) hg
    rw [Set.indicator_of_notMem hn, mul_zero]
  push Not at h
  rw [Finset.sum_eq_zero]
  · exact bot_le
  intro i hi
  have hn : s⁻¹ * t ∉ (B i : Set G) := h i hi
  rw [Set.indicator_of_notMem hn, mul_zero]

theorem main : H1 → H2 → OMA.R_mo_61091_R1_H2_R1.H1 := by
  classical
  intro finiteSelect compact G inst gen w vanish K hK hw blocks
  let P (i : ℕ) (B : Finset G) :=
    (∀ g ∈ B, ((i + 1 : ℕ) : ENNReal) * w g < 1) ∧
    ((i + 1 : ℕ) : ENNReal) < (∑ g ∈ B, w g ^ 2) ∧
    ∀ F U : Finset G, F ⊆ U → (∀ s ∈ F, ∀ g ∈ B, s * g ∈ U) →
      (F.card : ENNReal) * ((i + 1 : ℕ) : ENNReal) ^ 2 ≤ (U.card : ENNReal) * K
  have fresh (i : ℕ) (D : Finset G) : ∃ B, Disjoint D B ∧ P i B := by
    obtain ⟨B, avoid, size, expand⟩ := blocks (i + 1) D
    exact ⟨B, Finset.disjoint_left.mpr (fun ⦃g⦄ hD hB => (avoid g hB).1 hD),
      fun _ h => (avoid _ h).2, size, expand⟩
  obtain ⟨B, dis, good⟩ := disjoint_blocks P fresh
  have norm (i : ℕ) := normalize w (B i) (i + 1) (Nat.succ_pos _) (good i).1 (good i).2.1
  choose p mass dom using norm
  obtain ⟨A, R, L, hL, _, available⟩ :=
    finiteSelect G gen w vanish K hK hw
      ⟨B, p, dis, fun i => ⟨mass i, fun g hg => ⟨(good i).1 g hg, dom i g hg⟩,
        (good i).2.2⟩, amplified w K hw B p dis dom⟩
  let C (i : ℕ) := (insert 1 (A i ∪ (A i).image (fun g => g⁻¹))) ^ R i
  obtain ⟨S, inf, test⟩ := compact G C L (by
    intro m U
    obtain ⟨T, _, here, tests⟩ := available m U
    exact ⟨T, here, tests⟩)
  exact ⟨S, inf, L, hL, test⟩

end OMA.R_mo_61091_R1_H2_R1_H1_R1

