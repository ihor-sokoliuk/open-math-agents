import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R1

-- Credit: @ihor-sokoliuk

/-! # The monotone series indexed by inverse levels

The public note #1251698 by @Deldor14 points to an earlier telescoping
jump identity. Here jumps of arbitrary size are split into unit levels.
The new input involves only the times at which levels are crossed. We
also realize every admissible sequence of times by an order function. -/

open Filter

namespace OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R2

/-- At the cutoff B, h k is the first n ≥ B+1 where f n exceeds k+2.
A n k is the potential for order k+2. -/
def H1 : Prop :=
  ∀ (f h : ℕ → ℕ) (B : ℕ), Monotone f → Tendsto f atTop atTop → 2 ≤ f (B+1) →
    (∀ k n, h k ≤ n ↔ B+1 ≤ n ∧ k+2 < f n) →
    let A := fun n k : ℕ =>
      (((k : ℝ)+1) * ∏ i ∈ Finset.Icc (n+1) (n+k+1), (i : ℝ))⁻¹
    ∃ q : ℚ, Erdos270.series f + (∑' k : ℕ, (A (h k) k - A (h k) (k+1))) = (q : ℝ)

/-- All summands are positive. Repeated times encode a jump across
several levels. There is no restriction on finitely many initial
crossing times except positivity and monotonicity. -/
def H2 : Prop :=
  ∀ h : ℕ → ℕ, Monotone h → (∀ k, 0 < h k) → (∀ᶠ k in atTop, k+2 < h k) →
    let A := fun n k : ℕ =>
      (((k : ℝ)+1) * ∏ i ∈ Finset.Icc (n+1) (n+k+1), (i : ℝ))⁻¹
    Irrational (∑' k : ℕ, (A (h k) k - A (h k) (k+1)))

lemma crossing_times (f : ℕ → ℕ) (B : ℕ) (hf : Monotone f) (ht : Tendsto f atTop atTop)
    (hd : ∀ᶠ n in atTop, f n ≤ n) :
    ∃ h : ℕ → ℕ, Monotone h ∧ (∀ k, 0 < h k) ∧ (∀ᶠ k in atTop, k+2 < h k) ∧
      ∀ k n, h k ≤ n ↔ B+1 ≤ n ∧ k+2 < f n := by
  have ex (k : ℕ) : ∃ n : ℕ, B+1 ≤ n ∧ k+2 < f n :=
    ((eventually_ge_atTop (B+1)).and (ht.eventually_gt_atTop (k+2))).exists
  let h := fun k => Nat.find (ex k)
  have cut (k n : ℕ) : h k ≤ n ↔ B+1 ≤ n ∧ k+2 < f n := by
    constructor
    · intro hn
      have hx : B+1 ≤ h k ∧ k+2 < f (h k) := Nat.find_spec (ex k)
      exact ⟨hx.1.trans hn, hx.2.trans_le (hf hn)⟩
    · exact fun hn => Nat.find_min' (ex k) hn
  refine ⟨h, ?_, ?_, ?_, cut⟩
  · intro i j hij
    have hx := (cut j (h j)).mp le_rfl
    exact (cut i (h j)).mpr ⟨hx.1, by omega⟩
  · intro k
    exact (Nat.succ_pos B).trans_le ((cut k (h k)).mp le_rfl).1
  · obtain ⟨M, hM⟩ := eventually_atTop.1 hd
    filter_upwards [eventually_ge_atTop M] with k hk
    have hle := hM (k+2) (by omega)
    exact lt_of_not_ge fun e => (not_lt.mpr hle) ((cut _ _).mp e).2

/-- Conversely, f n minus two counts the levels crossed by time n.
Taking the first level not yet reached works even with ties. -/
lemma realize_times (h : ℕ → ℕ) (hh : Monotone h) (hp : ∀ k, 0 < h k)
    (hd : ∀ᶠ k in atTop, k+2 < h k) :
    ∃ f : ℕ → ℕ, Monotone f ∧ Tendsto f atTop atTop ∧ (∀ᶠ n in atTop, f n ≤ n) ∧
      2 ≤ f (0+1) ∧ ∀ k n, h k ≤ n ↔ 0+1 ≤ n ∧ k+2 < f n := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 hd
  have ex (n : ℕ) : ∃ k, n < h k := ⟨M+n, by have := hM (M+n) (by omega); omega⟩
  let f := fun n => Nat.find (ex n) + 2
  have cut (k n : ℕ) : h k ≤ n ↔ 0+1 ≤ n ∧ k+2 < f n := by
    unfold f
    constructor
    · intro e
      refine ⟨(hp k).trans_le e, ?_⟩
      have hlt : k < Nat.find (ex n) := by
        by_contra! hge
        exact (not_lt.mpr ((hh hge).trans e)) (Nat.find_spec (ex n))
      omega
    · rintro ⟨_, hlt⟩
      exact not_lt.mp (Nat.find_min (ex n) (show k < Nat.find (ex n) by omega))
  refine ⟨f, ?_, ?_, ?_, by unfold f; omega, cut⟩
  · intro n m hnm
    exact Nat.add_le_add_right (Nat.find_min' (ex n)
      (hnm.trans_lt (Nat.find_spec (ex m)))) _
  · apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (h k)] with n hn
    have := ((cut k n).mp hn).2
    omega
  · filter_upwards [eventually_ge_atTop (M+2)] with n hn
    have he := hM (n-2) (by omega)
    have hle := Nat.find_min' (ex n) (show n < h (n-2) by omega)
    unfold f
    omega

lemma transfer (identity : H1) (f h : ℕ → ℕ) (B : ℕ)
    (hf : Monotone f) (ht : Tendsto f atTop atTop) (hb : 2 ≤ f (B+1))
    (cut : ∀ k n, h k ≤ n ↔ B+1 ≤ n ∧ k+2 < f n) :
    let A := fun n k : ℕ =>
      (((k : ℝ)+1) * ∏ i ∈ Finset.Icc (n+1) (n+k+1), (i : ℝ))⁻¹
    Irrational (Erdos270.series f) ↔ Irrational (∑' k : ℕ, (A (h k) k - A (h k) (k+1))) := by
  obtain ⟨q, eq⟩ := identity f h B hf ht hb cut
  dsimp only
  rw [eq_sub_of_add_eq eq, irrational_ratCast_sub_iff]

theorem necessary (identity : H1) (orig : OMA.R_Erdos270_erdos_270_variants_monotone_R1.H1) :
    H2 := by
  intro h hh hp hd
  obtain ⟨f, hf, ht, hle, hb, cut⟩ := realize_times h hh hp hd
  exact (transfer identity f h 0 hf ht hb cut).mp (orig f hf ht hle)

theorem main : H1 → H2 → OMA.R_Erdos270_erdos_270_variants_monotone_R1.H1 := by
  intro identity inv f hf ht hd
  obtain ⟨B, hB⟩ := eventually_atTop.1 (ht.eventually_ge_atTop 2)
  obtain ⟨h, hh, hp, hlate, cut⟩ := crossing_times f B hf ht hd
  exact (transfer identity f h B hf ht (hB _ (by omega)) cut).mpr (inv h hh hp hlate)

end OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R2
