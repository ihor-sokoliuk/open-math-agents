import OMAReductions.R_Green23_green_23_R1
import Mathlib

/-!
# A finite Gram certificate for Pythagorean recurrence

Credit: @ihor-sokoliuk

The remaining input H1 involves only finite real matrices and cross products
of positive integers. The rows are linear forms on the positive coordinates.
Their total squared value at the all-ones phase is at least one. Their total
diagonal weight is small. After grouping the off-diagonal terms by equal
ratios, a positive coefficient is allowed only at a Pythagorean leg ratio.
-/

open MeasureTheory Finset
open scoped Classical

namespace OMA.R_Green23_green_23_R1_H2_R2

/-- Arbitrarily small diagonal cost. No measure or phase variable is needed.
The cross products group ordered entries of the Gram matrix by rational ratio. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (M N : ℕ) (A : Fin M → Fin N → ℝ),
    1 ≤ ∑ k, (∑ i, A k i) ^ 2 ∧
    (∑ i, ∑ k, (A k i) ^ 2) ≤ ε ∧
    ∀ p : Fin N × Fin N, p.1 ≠ p.2 →
      0 < (∑ q ∈ (univ : Finset (Fin N × Fin N)).filter
          (fun q => q.1 ≠ q.2 ∧ (q.1.val + 1) * (p.2.val + 1) =
            (p.1.val + 1) * (q.2.val + 1)), ∑ k, A k q.1 * A k q.2) →
      ∃ t : ℕ, t ≤ (p.1.val + 1) + (p.2.val + 1) ∧
        (p.1.val + 1) ^ 2 + (p.2.val + 1) ^ 2 = t ^ 2

/-- Each squared linear form retains the contribution of the trivial atom. -/
def H2 : Prop :=
  ∀ (σ : Measure (ℕ → ℂ)), IsFiniteMeasure σ →
    (∀ᵐ f ∂σ, ∀ r : ℕ, 0 < r → ‖f r‖ = 1) →
    ∀ K : ℕ → ℕ → ℝ,
      (∀ r s : ℕ, 0 < r → 0 < s → (∫ f, f r * star (f s) ∂σ) = (K r s : ℂ)) →
      ∀ (N : ℕ) (x : Fin N → ℕ) (a : Fin N → ℝ),
        σ.real {fun _ => (1 : ℂ)} * (∑ i, a i) ^ 2 ≤
          ∑ p : Fin N × Fin N, a p.1 * a p.2 * K (x p.1 + 1) (x p.2 + 1)

/-- Positive and negative coefficients may cancel within a fiber. -/
lemma grouped_nonpos {α β : Type} [DecidableEq β] (S : Finset α)
    (f : α → β) (c K : α → ℝ)
    (hn : ∀ i, 0 ≤ K i) (he : ∀ i j, f i = f j → K i = K j)
    (hz : ∀ i ∈ S, 0 < ∑ j ∈ S.filter (fun j => f j = f i), c j → K i = 0) :
    ∑ i ∈ S, c i * K i ≤ 0 := by
  have hmap : ∀ i ∈ S, f i ∈ S.image f := fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hmap (fun i => c i * K i)]
  refine sum_nonpos fun b hb => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  calc
    _ = (∑ j ∈ S.filter (fun j => f j = f i), c j) * K i := by
      rw [sum_mul]
      exact sum_congr rfl fun j hj => by rw [he j i (mem_filter.mp hj).2]
    _ ≤ 0 := by
      rcases le_or_gt (∑ j ∈ S.filter (fun j => f j = f i), c j) 0 with h | h
      · exact mul_nonpos_of_nonpos_of_nonneg h (hn i)
      · rw [hz i hi h,mul_zero]

/-- Only positive coordinates are used even though the ambient space starts at zero. -/
lemma ratio_identity (f : ℕ → ℂ) (hu : ∀ r : ℕ, 0 < r → ‖f r‖ = 1)
    (hm : ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s)
    {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a * d = c * b) : f a * star (f b) = f c * star (f d) := by
  have h (x : ℕ) (hx : 0 < x) : f x * star (f x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu _ hx]
    norm_num
  have eq : f a * f d = f c * f b := by rw [← hm _ _ ha hd, he, hm _ _ hc hb]
  calc
    _ = f a * f d * (star (f b) * star (f d)) := by
      conv_lhs => rw [← mul_one (f a * _), ← h d hd]
      ring
    _ = f c * star (f d) := by
      rw [eq]
      conv_rhs => rw [← mul_one (f c * _), ← h b hb]
      ring

/-- A leg ratio can be checked by a bounded square test. For the reverse
direction use m = t + a and n = b, with no coprimality or parity conditions. -/
lemma leg_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (∃ m n : ℕ, 0 < n ∧ n < m ∧ a * (2 * m * n) = (m ^ 2 - n ^ 2) * b) ↔
    ∃ t : ℕ, t ≤ a + b ∧ a ^ 2 + b ^ 2 = t ^ 2 := by
  constructor
  · rintro ⟨m,n,hn,hnm,he⟩
    have hm := hn.trans hnm
    have hs : n ^ 2 ≤ m ^ 2 := (Nat.pow_lt_pow_left hnm (by decide : 2 ≠ 0)).le
    have h : (a ^ 2 + b ^ 2) * (2 * m * n) ^ 2 = (b * (m ^ 2 + n ^ 2)) ^ 2 := by
      rw [add_mul, ← mul_pow, he]
      zify [hs]
      ring
    have hsq : IsSquare (a ^ 2 + b ^ 2) := by
      apply Rat.isSquare_natCast_iff.mp
      refine ⟨((b * (m ^ 2 + n ^ 2) : ℕ) : ℚ) / ((2 * m * n : ℕ) : ℚ), ?_⟩
      rw [← sq, div_pow, eq_div_iff (by positivity)]
      exact_mod_cast h
    obtain ⟨t,ht⟩ := hsq
    refine ⟨t,?_,by simpa only [sq] using ht⟩
    nlinarith
  · rintro ⟨t,_,ht⟩
    have hlt : b < t + a := by nlinarith
    refine ⟨t+a,b,hb,hlt,?_⟩
    have hle : b ^ 2 ≤ (t+a) ^ 2 := (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).le
    rw [show (t+a)^2 - b^2 = 2*a*(t+a) from (Nat.sub_eq_iff_eq_add hle).mpr (by nlinarith)]
    ring

/-- Cross multiplication on the displayed positive indices is precisely
equality of the rational key used in the finite sum. -/
lemma key_eq {N : ℕ} (p q : Fin N × Fin N) :
    ((p.1.val + 1 : ℕ) : ℚ) / ((p.2.val + 1 : ℕ) : ℚ) =
      ((q.1.val + 1 : ℕ) : ℚ) / ((q.2.val + 1 : ℕ) : ℚ) ↔
    (p.1.val + 1) * (q.2.val + 1) = (q.1.val + 1) * (p.2.val + 1) := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  norm_cast

/-- The atomic lower bound summed over the rows of the matrix. -/
lemma gram_lower {M N : ℕ} (A : Fin M → Fin N → ℝ) (K : ℕ → ℕ → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (ha : 1 ≤ ∑ k, (∑ i, A k i) ^ 2)
    (h : ∀ k, b * (∑ i, A k i) ^ 2 ≤
      ∑ p : Fin N × Fin N, A k p.1 * A k p.2 * K (p.1.val+1) (p.2.val+1)) :
    b ≤ ∑ p : Fin N × Fin N, (∑ k, A k p.1 * A k p.2) * K (p.1.val+1) (p.2.val+1) := by
  calc
    b ≤ b * ∑ k, (∑ i, A k i) ^ 2 := le_mul_of_one_le_right hb ha
    _ ≤ ∑ k, ∑ p : Fin N × Fin N, A k p.1 * A k p.2 * K (p.1.val+1) (p.2.val+1) := by
      rw [mul_sum]
      exact sum_le_sum fun k _ => h k
    _ = _ := by rw [sum_comm]; simp_rw [sum_mul]

/-- If no leg is positive, only the diagonal can give a positive
contribution after grouping. -/
lemma gram_upper {M N : ℕ} (A : Fin M → Fin N → ℝ)
    (K : ℕ → ℕ → ℝ)
    (hn : ∀ r s, 0 < r → 0 < s → 0 ≤ K r s)
    (he : ∀ a b c d, 0 < a → 0 < b → 0 < c → 0 < d → a * d = c * b → K a b = K c d)
    (hz : ∀ m n : ℕ, 0 < n → n < m → K (m ^ 2 - n ^ 2) (2 * m * n) ≤ 0)
    (hc : ∀ p : Fin N × Fin N, p.1 ≠ p.2 →
      0 < (∑ q ∈ (univ : Finset (Fin N × Fin N)).filter
          (fun q => q.1 ≠ q.2 ∧ (q.1.val + 1) * (p.2.val + 1) =
            (p.1.val + 1) * (q.2.val + 1)), ∑ k, A k q.1 * A k q.2) →
      ∃ t : ℕ, t ≤ (p.1.val + 1) + (p.2.val + 1) ∧
        (p.1.val + 1) ^ 2 + (p.2.val + 1) ^ 2 = t ^ 2) :
    (∑ p : Fin N × Fin N, (∑ k, A k p.1 * A k p.2) * K (p.1.val+1) (p.2.val+1)) ≤
      (∑ i, ∑ k, (A k i) ^ 2) * K 1 1 := by
  let key := fun p : Fin N × Fin N =>
    ((p.1.val + 1 : ℕ) : ℚ) / ((p.2.val + 1 : ℕ) : ℚ)
  let S := (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2)
  let C := fun p : Fin N × Fin N => ∑ k, A k p.1 * A k p.2
  let L := fun p : Fin N × Fin N => K (p.1.val+1) (p.2.val+1)
  have nonneg : ∀ p, 0 ≤ L p := fun p => hn _ _ (Nat.succ_pos _) (Nat.succ_pos _)
  have eq : ∀ p q, key p = key q → L p = L q :=
    fun p q h => he _ _ _ _ (by omega) (by omega) (by omega) (by omega) ((key_eq p q).mp h)
  have off : ∑ p ∈ S, C p * L p ≤ 0 := by
    apply grouped_nonpos S key C L nonneg eq
    intro p hp h
    have hf : S.filter (fun q => key q = key p) =
        univ.filter (fun q : Fin N × Fin N => q.1 ≠ q.2 ∧
          (q.1.val+1)*(p.2.val+1) = (p.1.val+1)*(q.2.val+1)) := by
      ext q
      simp only [S, mem_filter, key, key_eq, and_assoc]
    rw [hf] at h
    obtain ⟨m,n,hn',hm,hcross⟩ :=
      (leg_iff (a := p.1.val+1) (b := p.2.val+1) (by omega) (by omega)).mpr
        (hc p (mem_filter.mp hp).2 h)
    have hs : 0 < m ^ 2 - n ^ 2 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hm (by decide))
    have hm' := hn'.trans hm
    apply le_antisymm _ (nonneg p)
    exact (he _ _ _ _ (Nat.succ_pos _) (Nat.succ_pos _) hs (by positivity) hcross).le.trans
      (hz m n hn' hm)
  change ∑ p, C p * L p ≤ _
  rw [← sum_filter_add_sum_filter_not _ (fun p : Fin N × Fin N => p.1 ≠ p.2)]
  refine (add_le_add_left off _).trans ?_
  rw [zero_add, sum_filter, Fintype.sum_prod_type, sum_mul]
  have hd (i : Fin N) : L (i,i) = K 1 1 :=
    he _ _ 1 1 (by omega) (by omega) (by omega) (by omega) (by simp)
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  simp [hd, C, sq]

/-- No fixed width suffices for arbitrarily small diagonal cost. -/
lemma width_bound {M N : ℕ} (A : Fin M → Fin N → ℝ) {ε : ℝ}
    (ha : 1 ≤ ∑ k, (∑ i, A k i) ^ 2) (hc : (∑ i, ∑ k, (A k i) ^ 2) ≤ ε) :
    1 ≤ (N : ℝ) * ε := by
  refine ha.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)))
  rw [sum_comm (f := fun i k => A k i ^ 2), mul_sum]
  refine sum_le_sum fun k _ => ?_
  simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] using sum_mul_sq_le_sq_mul_sq univ (fun _ => 1 : Fin N → ℝ) (A k)

lemma invariant (σ : Measure (ℕ → ℂ))
    (hphase : ∀ᵐ f ∂σ, (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
      ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s)
    (K : ℕ → ℕ → ℝ)
    (hk : ∀ r s : ℕ, 0 < r → 0 < s → (∫ f, f r * star (f s) ∂σ) = (K r s : ℂ)) :
    ∀ a d c e, 0 < a → 0 < d → 0 < c → 0 < e → a * e = c * d → K a d = K c e := by
  intro a d c e ha hd hc he' hcross
  apply Complex.ofReal_injective
  rw [← hk a d ha hd, ← hk c e hc he']
  apply integral_congr_ae
  filter_upwards [hphase] with f hf
  exact ratio_identity f hf.1 hf.2 ha hd hc he' hcross

/-- The three edges of the Euler brick 44,117,240 have simultaneous
integral face diagonals 125,244,267. A single sum of three phases rules
out vanishing leg correlations once the atom exceeds one third.
This uses only the equality part of the kernel hypothesis. -/
lemma third_atom (squares : H2) (σ : Measure (ℕ → ℂ)) [IsFiniteMeasure σ]
    (hatom : σ.real Set.univ < 3 * σ.real {fun _ => (1 : ℂ)})
    (hphase : ∀ᵐ f ∂σ, (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
      ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s)
    (K : ℕ → ℕ → ℝ)
    (hk : ∀ r s : ℕ, 0 < r → 0 < s → (∫ f, f r * star (f s) ∂σ) = (K r s : ℂ)) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ 0 < K (m ^ 2 - n ^ 2) (2 * m * n) := by
  have hdiag (a : ℕ) (ha : 0 < a) : K a a = σ.real Set.univ := by
    apply Complex.ofReal_injective
    rw [← hk a a ha ha]
    have h : (fun f : ℕ → ℂ => f a * star (f a)) =ᵐ[σ] fun _ => (1 : ℂ) := by
      filter_upwards [hphase] with f hf
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf.1 a ha]
      norm_num
    rw [integral_congr_ae h, integral_const]
    simp [Complex.real_smul]
  by_contra! hz
  have hleg (a b t : ℕ) (ha : 0 < a) (hb : 0 < b) (ht : t ≤ a+b)
      (hs : a^2+b^2 = t^2) : K a b ≤ 0 := by
    obtain ⟨m,n,hn,hm,he⟩ := (leg_iff ha hb).mpr ⟨t,ht,hs⟩
    have hd := hn.trans hm
    have hleft : 0 < m^2 - n^2 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hm (by decide))
    rw [invariant σ hphase K hk a b _ _ ha hb hleft (by positivity) he]
    exact hz m n hn hm
  have hlow := squares σ inferInstance (hphase.mono fun _ h => h.1) K hk 3
    ![43,116,239] (fun _ => 1)
  rw [Fintype.sum_prod_type] at hlow
  norm_num [Fin.sum_univ_three, show (![43,116,239] : Fin 3 → ℕ) 2 = 239 by rfl] at hlow
  linarith only [hlow,hatom,hdiag 44 (by decide),hdiag 117 (by decide),hdiag 240 (by decide),
    hleg 44 117 125 (by decide) (by decide) (by decide) (by decide),
    hleg 117 44 125 (by decide) (by decide) (by decide) (by decide),
    hleg 44 240 244 (by decide) (by decide) (by decide) (by decide),
    hleg 240 44 244 (by decide) (by decide) (by decide) (by decide),
    hleg 117 240 267 (by decide) (by decide) (by decide) (by decide),
    hleg 240 117 267 (by decide) (by decide) (by decide) (by decide)]

/-- An atom-dependent choice of tolerance is possible because H1
holds for every positive tolerance, independently of the measure. -/
theorem main : H1 → H2 → OMA.R_Green23_green_23_R1.H2 := by
  intro cert squares σ fin hatom hphase K hk
  let b := σ.real {fun _ => (1 : ℂ)}
  have hb : 0 < b := ENNReal.toReal_pos hatom.ne' (measure_ne_top σ _)
  have hn : ∀ r s, 0 < r → 0 < s → 0 ≤ K r s := fun r s hr hs => (hk r s hr hs).2
  have he := invariant σ hphase K (fun r s hr hs => (hk r s hr hs).1)
  have hK : 0 ≤ K 1 1 := hn 1 1 (by decide) (by decide)
  let ε := b / (K 1 1 + 1)
  have hε : 0 < ε := div_pos hb (by positivity)
  obtain ⟨M,N,A,ha,hdiag,hc⟩ := cert ε hε
  by_contra! hz
  have hlow := gram_lower A K b hb.le ha fun k =>
    squares σ fin (hphase.mono fun _ h => h.1) K (fun r s hr hs => (hk r s hr hs).1) N Fin.val (A k)
  have hu := (hlow.trans (gram_upper A K hn he hz hc)).trans
    (mul_le_mul_of_nonneg_right hdiag hK)
  have eq : ε * (K 1 1 + 1) = b := div_mul_cancel₀ _ (by positivity)
  nlinarith


end OMA.R_Green23_green_23_R1_H2_R2

