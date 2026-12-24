import OMAReductions.R_wp_margulis_R1_H1_R1

-- Credit: @ihor-sokoliuk

/-!
A countable family of positive diagonal matrices suffices to visit
every nonempty open set from almost every starting lattice, even after
imposing arbitrarily large lower bounds on both successive diagonal ratios.
The family can be chosen independently of the invariant measure.
-/

namespace OMA.R_wp_margulis_R1_H1_R1_H1_R1

open MeasureTheory TopologicalSpace OMA.S_wp_margulis

noncomputable section

local instance (k : ℕ) : MeasurableSpace (LatticeSpace k) := borel (LatticeSpace k)

/-- A subsemigroup C of allowed motions P suffices for dense orbits
provided for each a in P one can find b and b*a both in C. -/
def H1 : Prop :=
  ∀ (G X : Type) [Group G] [TopologicalSpace G] [SecondCountableTopology G]
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MulAction G X] [ContinuousSMul G X]
    (P C : Set G), P.Nonempty → C ⊆ P →
    (∀ a ∈ C, ∀ b ∈ C, a * b ∈ C) → (∀ a ∈ P, ∃ b ∈ C, b * a ∈ C) →
    ∃ D ⊆ C, D.Countable ∧ ∀ μ : Measure X, IsProbabilityMeasure μ →
    (∀ a ∈ P, MeasurePreserving (fun x : X => a • x) μ μ) →
    (∀ S : Set X, MeasurableSet S →
      (∀ a ∈ P, (fun x : X => a • x) ⁻¹' S =ᵐ[μ] S) → μ S = 0 ∨ μ S = 1) →
    (∀ U : Set X, IsOpen U → U.Nonempty → μ U ≠ 0) →
    ∀ᵐ x ∂μ, Dense ((fun a : G => a • x) '' D)

/-- Classification when a countable set of motions has dense tails
arbitrarily far inside the positive Weyl chamber. -/
def H2 : Prop :=
  ∀ μ : Measure (LatticeSpace 3), IsProbabilityMeasure μ →
    (∀ a : SL 3, IsPositiveDiagonal a → LeftInvariant μ a) → CartanErgodic μ →
    (∀ S : Set (LatticeSpace 3), S.Countable → μ S = 0) →
    (∀ x : LatticeSpace 3,
      let O := {y | ∃ a : SL 3, IsPositiveDiagonal a ∧ a • x = y}
      IsClosed O → μ O = 0) →
    (∃ D : Set (SL 3), D.Countable ∧ (∀ a ∈ D, IsPositiveDiagonal a) ∧
      ∀ᵐ x ∂μ, ∀ n : ℕ, Dense {y | ∃ a ∈ D,
        (n : ℝ) * a.1 1 1 < a.1 0 0 ∧ (n : ℝ) * a.1 2 2 < a.1 1 1 ∧ a • x = y}) →
    IsHomogeneous μ

/-- The inherited finite-dimensional topology supplies a countable basis. -/
theorem countable_SL : SecondCountableTopology (SL 3) :=
  secondCountableTopology_induced (SL 3) (Fin 3 → Fin 3 → ℝ) (fun a => a.1)

theorem diagonal_entry {a : SL 3} (ha : IsPositiveDiagonal a) (b : SL 3) (i j : Fin 3) :
    (a*b).1 i j = a.1 i i * b.1 i j := by
  have he : a.1 = Matrix.diagonal (fun i => a.1 i i) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [h,ha.1 i j h]
  change (a.1 * b.1) i j = _
  conv_lhs => rw [he, Matrix.diagonal_mul]

theorem positive_mul {a b : SL 3} (ha : IsPositiveDiagonal a) (hb : IsPositiveDiagonal b) :
    IsPositiveDiagonal (a*b) := by
  constructor
  · intro i j h
    rw [diagonal_entry ha, hb.1 i j h, mul_zero]
  · intro i
    rw [diagonal_entry ha]
    exact mul_pos (ha.2 i) (hb.2 i)

/-- The chamber with both ratios greater than N is closed under
multiplication, and every positive diagonal can be shifted into it. -/
theorem chamber (N : ℝ) (hN : 1 ≤ N) :
    let C := {a : SL 3 | IsPositiveDiagonal a ∧
      N * a.1 1 1 < a.1 0 0 ∧ N * a.1 2 2 < a.1 1 1}
    (∀ a ∈ C, ∀ b ∈ C, a*b ∈ C) ∧
    ∀ a : SL 3, IsPositiveDiagonal a → ∃ b ∈ C, b*a ∈ C := by
  intro C
  have hpos : 0 < N := by linarith
  constructor
  · rintro a ⟨ha,ha1,ha2⟩ b ⟨hb,hb1,hb2⟩
    have step (x y u v : ℝ) (hy : 0 < y) (hv : 0 < v)
        (hx : N*y < x) (hu : N*v < u) : N*(y*v) < x*u := by
      have h : v < u := lt_of_le_of_lt (le_mul_of_one_le_left hv.le hN) hu
      rw [← mul_assoc]
      exact mul_lt_mul hx h.le hv ((mul_pos hpos hy).trans hx).le
    refine ⟨positive_mul ha hb,?_,?_⟩
    · rw [diagonal_entry ha,diagonal_entry ha]
      exact step _ _ _ _ (ha.2 1) (hb.2 1) ha1 hb1
    · rw [diagonal_entry ha,diagonal_entry ha]
      exact step _ _ _ _ (ha.2 2) (hb.2 2) ha2 hb2
  · intro a ha
    let r := max N (max (N*a.1 1 1 / a.1 0 0) (N*a.1 2 2 / a.1 1 1)) + 1
    have hr : max N (max (N*a.1 1 1 / a.1 0 0) (N*a.1 2 2 / a.1 1 1)) < r :=
      lt_add_one _
    obtain ⟨h0,h1,h2⟩ := (show N < r ∧ N*a.1 1 1 / a.1 0 0 < r ∧
      N*a.1 2 2 / a.1 1 1 < r by simpa only [max_lt_iff] using hr)
    have h : 0 < r := hpos.trans h0
    let b : SL 3 := ⟨Matrix.diagonal ![r,1,r⁻¹], by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      change r * 1 * r⁻¹ = 1
      simp [h.ne']⟩
    have hb : IsPositiveDiagonal b := by
      constructor
      · intro i j hij
        simp [b,hij]
      · intro i
        fin_cases i <;> simp [b,h,inv_pos]
    have hb0 : b.1 0 0 = r := Matrix.diagonal_apply_eq _ _
    have hb1 : b.1 1 1 = 1 := Matrix.diagonal_apply_eq _ _
    have hb2 : b.1 2 2 = r⁻¹ := Matrix.diagonal_apply_eq _ _
    refine ⟨b,⟨hb,?_,?_⟩,positive_mul hb ha,?_,?_⟩
    · rwa [hb0,hb1,mul_one]
    · rwa [hb1,hb2,← div_eq_mul_inv, div_lt_iff₀ h, one_mul]
    · rw [diagonal_entry hb, diagonal_entry hb,hb0,hb1,one_mul]
      exact (div_lt_iff₀ (ha.2 0)).mp h1
    · rw [diagonal_entry hb, diagonal_entry hb,hb1,hb2,one_mul,
        mul_left_comm,← div_eq_inv_mul,div_lt_iff₀ h,mul_comm _ r]
      exact (div_lt_iff₀ (ha.2 1)).mp h2

/-- One family works for all full-support Cartan-ergodic invariant probabilities. -/
theorem dense_tails (density : H1) :
    ∃ D : Set (SL 3), D.Countable ∧ (∀ a ∈ D, IsPositiveDiagonal a) ∧
      ∀ μ : Measure (LatticeSpace 3), IsProbabilityMeasure μ →
      (∀ a : SL 3, IsPositiveDiagonal a → LeftInvariant μ a) → CartanErgodic μ →
      (∀ U : Set (LatticeSpace 3), IsOpen U → U.Nonempty → μ U ≠ 0) →
      ∀ᵐ x ∂μ, ∀ n : ℕ, Dense {y | ∃ a ∈ D,
        (n : ℝ) * a.1 1 1 < a.1 0 0 ∧ (n : ℝ) * a.1 2 2 < a.1 1 1 ∧ a • x = y} := by
  have : SecondCountableTopology (SL 3) := countable_SL
  have : BorelSpace (LatticeSpace 3) := ⟨rfl⟩
  let P := {a : SL 3 | IsPositiveDiagonal a}
  have hp : P.Nonempty := by
    refine ⟨1,?_,?_⟩
    · intro i j h
      change (1 : Matrix (Fin 3) (Fin 3) ℝ) i j = 0
      simp [h]
    · intro i
      change 0 < (1 : Matrix (Fin 3) (Fin 3) ℝ) i i
      simp
  let C (n : ℕ) := {a : SL 3 | IsPositiveDiagonal a ∧
    ((n : ℝ)+1) * a.1 1 1 < a.1 0 0 ∧ ((n : ℝ)+1) * a.1 2 2 < a.1 1 1}
  have ch (n : ℕ) := chamber ((n : ℝ)+1) (by simp)
  choose D hsub hc hd using fun n : ℕ =>
    density (SL 3) (LatticeSpace 3) P (C n) hp (fun _ h => h.1) (ch n).1 (ch n).2
  refine ⟨⋃ n, D n,Set.countable_iUnion hc,?_,?_⟩
  · intro a ha
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ha
    exact (hsub n hn).1
  intro μ hprob hi he hs
  have mp (a : SL 3) (ha : a ∈ P) : MeasurePreserving (fun x : LatticeSpace 3 => a • x) μ μ :=
    ⟨(continuous_const_smul a).measurable,hi a ha⟩
  have all : ∀ᵐ x ∂μ, ∀ n : ℕ, Dense ((fun a : SL 3 => a • x) '' D n) :=
    ae_all_iff.mpr fun n => hd n μ hprob mp he hs
  filter_upwards [all] with x hx
  intro n
  apply (hx n).mono
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨pos,h1,h2⟩ := hsub n ha
  refine ⟨a,Set.mem_iUnion.mpr ⟨n,ha⟩,?_,?_,rfl⟩
  · exact lt_trans (mul_lt_mul_of_pos_right (lt_add_one _) (pos.2 1)) h1
  · exact lt_trans (mul_lt_mul_of_pos_right (lt_add_one _) (pos.2 2)) h2

/-- Conversely, density under countably many preserving maps already
implies full support. This direction does not require ergodicity. -/
theorem full_of_dense {G X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SMul G X] (D : Set G) (μ : Measure X) [IsProbabilityMeasure μ]
    (hc : D.Countable) (hi : ∀ a ∈ D, MeasurePreserving (fun x : X => a • x) μ μ)
    (hd : ∀ᵐ x ∂μ, Dense ((fun a : G => a • x) '' D)) :
    ∀ U : Set X, IsOpen U → U.Nonempty → μ U ≠ 0 := by
  intro U ho hn hz
  have miss (a : G) (ha : a ∈ D) : ∀ᵐ x ∂μ, a • x ∉ U := by
    rw [ae_iff]
    simpa only [not_not, Set.preimage] using
      ((hi a ha).measure_preimage ho.measurableSet.nullMeasurableSet).trans hz
  obtain ⟨x,hx,hm⟩ := (hd.and ((ae_ball_iff hc).mpr miss)).exists
  obtain ⟨_,hu,a,ha,rfl⟩ := hx.inter_open_nonempty U ho hn
  exact hm a ha hu

theorem main : H1 → H2 → OMA.R_wp_margulis_R1_H1_R1.H1 := by
  intro density classify μ hp hi he hc hn hs
  obtain ⟨D,hcD,hpD,hd⟩ := dense_tails density
  refine classify μ hp hi he hc ?_ ⟨D,hcD,hpD,hd μ hp hi he hs⟩
  intro x
  have transfer {A B : Set (LatticeSpace 3)} (h : IsClosed A → μ A = 0) (e : A = B) :
      IsClosed B → μ B = 0 := e ▸ h
  refine transfer (hn x) ?_
  -- The logarithm calculation is adapted from mem_cartan in
  -- reductions/wp-margulis.R1.H1.R1.lean to identify its private orbit.
  ext y
  constructor
  · rintro ⟨a,⟨t,rfl⟩,hy⟩
    refine ⟨_,⟨?_,?_⟩,hy⟩
    · intro i j hij
      change Matrix.diagonal (fun p => Real.exp (t.toAdd.val p)) i j = 0
      simp [hij]
    · intro i
      change 0 < Matrix.diagonal (fun p => Real.exp (t.toAdd.val p)) i i
      simpa only [Matrix.diagonal_apply_eq] using Real.exp_pos (t.toAdd.val i)
  · rintro ⟨a,ha,hy⟩
    have hd : a.1 = Matrix.diagonal (fun i => a.1 i i) := by
      ext i j
      by_cases h : i = j
      · subst j
        simp
      · simp [h,ha.1 i j h]
    have hprod : (∏ i, a.1 i i) = 1 :=
      Matrix.det_diagonal.symm.trans ((congrArg Matrix.det hd).symm.trans a.2)
    let t : Fin 3 → ℝ := fun i => Real.log (a.1 i i)
    have ht : (∑ i, t i) = 0 := by
      apply Real.exp_injective
      rw [Real.exp_sum, Real.exp_zero, ← hprod]
      exact Finset.prod_congr rfl fun i _ => Real.exp_log (ha.2 i)
    refine ⟨a,⟨Multiplicative.ofAdd ⟨t,ht⟩,?_⟩,hy⟩
    apply Subtype.ext
    change Matrix.diagonal (fun i => Real.exp (t i)) = a.1
    exact (congrArg Matrix.diagonal (funext fun i => Real.exp_log (ha.2 i))).trans hd.symm

end

end OMA.R_wp_margulis_R1_H1_R1_H1_R1
