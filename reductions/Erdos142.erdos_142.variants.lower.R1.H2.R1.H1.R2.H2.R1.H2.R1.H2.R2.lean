import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R1
import Mathlib

/-!
# An averaged residue collision criterion for the physical increment

The [parent](Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R1.H2.R1.lean)
uses one-based indices and intersects the physical progression with S.
Here the open estimate only counts ordered distinct pairs weighted by
how often a stride divides their difference. The longest class has
length at most the ceiling of N/q, and the shortest has length at least
the floor. We use those two bounds separately for density and length.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2

open Finset Real

/-- An open average collision estimate over strides, counting no diagonal.
The length condition uses the floor of N/q for every stride. -/
def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ D L T : ℝ, 0 < D ∧ ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Icc 1 N → 0 < S.card →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    let p := max 2 (log (2 * (N : ℝ) / (S.card : ℝ)))
    T < p → L * sqrt p ≤ log (log (N : ℝ)) →
    ∃ Q : Finset ℕ,
      (∀ q ∈ Q, 0 < q ∧ 2 ≤ N/q ∧
        log (log (N : ℝ)) ≤ log (log ((N/q : ℕ) : ℝ)) + D / sqrt p) ∧
      3 * S.card * S.card * (∑ q ∈ Q, ((N-1)/q + 1)) <
      N * (∑ x ∈ S, ∑ y ∈ S.erase x,
      (Q.filter fun q => (y-1)%q = (x-1)%q).card)

/-- Simultaneous double count for any family of finite colorings. -/
def H2 : Prop :=
  ∀ (S Q : Finset ℕ) (c : ℕ → ℕ → ℕ),
    (∀ q ∈ Q, ∀ x ∈ S, c q x < q) →
    (∑ x ∈ S, ∑ y ∈ S.erase x,
      (Q.filter fun q => c q y = c q x).card) =
    ∑ q ∈ Q, ∑ r ∈ range q,
      let u := (S.filter fun x => c q x = r).card
      u * (u - 1)

theorem extract (collisions : H2) (N : ℕ) (S Q : Finset ℕ) (c : ℕ → ℕ → ℕ)
    (hc : ∀ q ∈ Q, ∀ x ∈ S, c q x < q) (gain : 3 * S.card * S.card * (∑ q ∈ Q, ((N-1)/q + 1)) <
      N * (∑ x ∈ S, ∑ y ∈ S.erase x,
      (Q.filter fun q => c q y = c q x).card)) :
    ∃ q ∈ Q, ∃ r < q, 3 * S.card * ((N-1)/q + 1) <
      N * (S.filter fun x => c q x = r).card := by
  rw [collisions S Q c hc, mul_sum, mul_sum] at gain
  by_contra! miss
  apply gain.not_ge
  apply sum_le_sum
  intro q hq
  have total : S.card = ∑ r ∈ range q, (S.filter fun x => c q x = r).card :=
    card_eq_sum_card_fiberwise (f := c q) (fun x hx => mem_range.mpr (hc q hq x hx))
  let m := (N-1)/q + 1
  calc
    _ ≤ ∑ r ∈ range q, (3*S.card*m) * (S.filter fun x => c q x = r).card := by
      rw [mul_sum]
      apply sum_le_sum
      intro r hr
      let u := (S.filter fun x => c q x = r).card
      calc
        N * (u * (u-1)) ≤ N * (u * u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = (N*u)*u := (mul_assoc _ _ _).symm
        _ ≤ (3*S.card*m)*u := Nat.mul_le_mul_right _ (miss q hq r (mem_range.mp hr))
    _ = _ := by rw [← mul_sum, ← total]; unfold m; ring

/-- The residue is taken on x-1 so that r+1 is the first physical point. -/
theorem physical {N q r : ℕ} {S : Finset ℕ} (inside : S ⊆ Icc 1 N)
    (hq : 0 < q) (long : 2 ≤ N/q) (hr : r < q) :
    let M := (N-(r+1))/q + 1
    N/q ≤ M ∧ M ≤ (N-1)/q + 1 ∧
    (∀ i ∈ Icc 1 M, r+1 + (i-1)*q ∈ Icc 1 N) ∧
    ((Icc 1 M).image (fun i => r+1 + (i-1)*q)) ∩ S =
        S.filter (fun x => (x-1)%q = r) := by
  intro M
  have low : N/q ≤ M := by
    have le : N/q - 1 ≤ (N-(r+1))/q := by
      rw [Nat.le_div_iff_mul_le hq, Nat.sub_mul, one_mul]
      have := Nat.div_mul_le_self N q
      omega
    unfold M
    omega
  have high : M ≤ (N-1)/q + 1 :=
    Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _
  have start : r+1 ≤ N := by
    have := (Nat.le_div_iff_mul_le hq).mp long
    omega
  refine ⟨low, high, ?_, ?_⟩
  · intro i hi
    have le := (mem_Icc.mp hi).2
    have hl : i-1 ≤ (N-(r+1))/q := by unfold M at le; omega
    have step := (Nat.le_div_iff_mul_le hq).mp hl
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  ext x
  rw [mem_inter, mem_filter]
  constructor
  · rintro ⟨hx, hs⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    refine ⟨hs, ?_⟩
    rw [show r+1 + (i-1)*q - 1 = r + (i-1)*q by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · rintro ⟨hs, eq⟩
    obtain ⟨lo, hi⟩ := mem_Icc.mp (inside hs)
    have dec := Nat.mod_add_div (x-1) q
    rw [eq, mul_comm q] at dec
    have le : (x-1)/q ≤ (N-(r+1))/q := by
      apply (Nat.le_div_iff_mul_le hq).mpr
      omega
    refine ⟨mem_image.mpr ⟨(x-1)/q + 1, mem_Icc.mpr ⟨Nat.succ_pos _, Nat.add_le_add_right le _⟩, ?_⟩, hs⟩
    rw [Nat.add_sub_cancel]
    omega

theorem log_gain {N M s u : ℕ} (hs : 0 < s) (hM : 2 ≤ M)
    (gain : 3*s*M < N*u) (p : ℝ) (hp : 3 < p)
    (budget : log (2 * (N:ℝ) / s) ≤ p) :
    0 < u ∧ max 2 (log (2 * (M:ℝ) / u)) + 1 ≤ p := by
  have hu : 0 < u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at gain
    omega
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hm' : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have grow : (3:ℝ) * s * M < (N:ℝ)*u := by exact_mod_cast gain
  have ratio : 3 * (2 * (M:ℝ) / u) ≤ 2 * (N:ℝ) / s := by
    field_simp
    nlinarith
  have logs := (Real.log_le_log (by positivity) ratio).trans budget
  rw [Real.log_mul (by norm_num) (by positivity)] at logs
  have h3 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  refine ⟨hu, ?_⟩
  apply le_sub_iff_add_le.mp
  exact max_le (by linarith) (by linarith)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro estimate count k hk
  obtain ⟨D, L, T, hd, step⟩ := estimate k hk
  refine ⟨D, L, max T 3, hd, ?_⟩
  intro N S hn hs pos free p hp budget
  have hp3 := (le_max_right T 3).trans_lt hp
  obtain ⟨Q, hQ, gain⟩ := step N S hn hs pos free ((le_max_left T 3).trans_lt hp) budget
  let c := fun q x : ℕ => (x-1)%q
  have hc : ∀ q ∈ Q, ∀ x ∈ S, c q x < q :=
    fun q hq x _ => Nat.mod_lt _ (hQ q hq).1
  obtain ⟨q, hq, r, hr, more⟩ := extract count N S Q c hc gain
  obtain ⟨hq0, long, length⟩ := hQ q hq
  let M := (N-(r+1))/q + 1
  obtain ⟨lo, hi, inside, eq⟩ := physical hs hq0 long hr
  have hM : 2 ≤ M := long.trans lo
  have dens := lt_of_le_of_lt (Nat.mul_le_mul_left (3*S.card) hi) more
  obtain ⟨hit, rise⟩ := log_gain pos hM dens p hp3 (le_max_right _ _)
  refine ⟨r+1, q, M, hq0, hM, inside, ?_⟩
  dsimp only
  rw [eq]
  refine ⟨hit, rise, length.trans (add_le_add_left ?_ _)⟩
  have low : (1:ℝ) < ((N/q : ℕ) : ℝ) := by exact_mod_cast (show 1 < N/q by omega)
  exact Real.log_le_log (Real.log_pos low)
    (Real.log_le_log (by linarith) (by exact_mod_cast lo))

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2

