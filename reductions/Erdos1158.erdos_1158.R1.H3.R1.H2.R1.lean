import OMAReductions.R_Erdos1158_erdos_1158_R1_H3_R1

/-!
# Sparse constructions for the integer-power lower bound

Use the exponents of @Oceanswave's integer-power formulation. It suffices
to construct a family at a single freely chosen size in each sufficiently
late block from 2^(k²) to 2^((k+1)²). The size may depend on the precision.
At twice the precision the exponent slack pays for two consecutive blocks.
-/
-- Credit: @ihor-sokoliuk

open Finset Hypergraph
open scoped Classical

namespace OMA.R_Erdos1158_erdos_1158_R1_H3_R1_H2_R1

/-- The remaining construction problem, only once per block. -/
def H1 : Prop :=
  ∀ t r : ℕ, 2 ≤ t → 2 ≤ r → (3 ≤ t ∨ 4 ≤ r) →
    ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ n : ℕ, 2 ^ (k ^ 2) ≤ n ∧ n ≤ 2 ^ ((k + 1) ^ 2) ∧
        ∃ G : Finset (Finset (Fin n)), G.IsUniform t ∧
          ¬ G.ContainsCompletePartiteHypergraph t r ∧
          n ^ (t * m * r ^ (t - 1) - m - r ^ (t - 1)) ≤ G.card ^ (m * r ^ (t - 1))

/-- Adding isolated vertices cannot reduce the extremal edge count. -/
def H2 : Prop :=
  ∀ t r : ℕ, Monotone (fun n => partiteExtremalNumber n t r)

theorem partite_eq (n t r : ℕ) :
    partiteExtremalNumber n t r =
    (((univ : Finset (Fin n)).powersetCard t).powerset.filter
      fun G => ¬ G.ContainsCompletePartiteHypergraph t r).sup card := by
  unfold partiteExtremalNumber extremalNumber
  apply congrArg (fun s : Finset (Finset (Finset (Fin n))) => s.sup card)
  exact Finset.filter_congr_decidable _ _ _

theorem family_le {t r n : ℕ} {G : Finset (Finset (Fin n))} (hu : G.IsUniform t)
    (hf : ¬ G.ContainsCompletePartiteHypergraph t r) :
    G.card ≤ partiteExtremalNumber n t r := by
  rw [partite_eq]
  exact Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr fun E hE =>
    mem_powersetCard.mpr ⟨subset_univ _, hu E hE⟩, hf⟩)

theorem attained (t r n : ℕ) (hr : 0 < r) :
    ∃ G : Finset (Finset (Fin n)), G.IsUniform t ∧
      ¬ G.ContainsCompletePartiteHypergraph t r ∧ partiteExtremalNumber n t r = G.card := by
  rw [partite_eq]
  let s := (((univ : Finset (Fin n)).powersetCard t).powerset.filter
    fun G => ¬ G.ContainsCompletePartiteHypergraph t r)
  have hs : s.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    rintro ⟨f, hf⟩
    exact notMem_empty _ (hf (fun _ => ⟨0, hr⟩))
  obtain ⟨G, hG, he⟩ := exists_mem_eq_sup s hs card
  obtain ⟨hu, hf⟩ := mem_filter.mp hG
  exact ⟨G, fun E hE => (mem_powersetCard.mp (mem_powerset.mp hu hE)).2, hf, he⟩

/-- Two blocks cost at most the extra unit of exponent when k is large. -/
theorem gap_bound (A B k : ℕ) (hk : 16 * A + 1 ≤ k) (hB : 2 * A + 1 ≤ B) :
    (k + 2) ^ 2 * (A * 2) ≤ k ^ 2 * B := by
  have h1 : 1 ≤ k := by omega
  have h2 : 16 * A ≤ k := by omega
  nlinarith only [Nat.mul_le_mul_left k h2, Nat.mul_le_mul_left (8 * A) h1,
    Nat.mul_le_mul_left (k ^ 2) hB]

/-- Interpolate from any one good size in each late block. -/
theorem interpolate (f : ℕ → ℕ) (hf : Monotone f) (A B D : ℕ)
    (hB : 2 * A + 1 ≤ B) (K : ℕ)
    (good : ∀ k : ℕ, K ≤ k → ∃ u : ℕ, 2 ^ (k ^ 2) ≤ u ∧
      u ≤ 2 ^ ((k + 1) ^ 2) ∧ u ^ B ≤ f u ^ (D * 2)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ^ A ≤ f n ^ D := by
  let L := max K (16 * A + 1)
  refine ⟨2 ^ ((L + 1) ^ 2), ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by positivity) hn).ne'
  have hL : L + 1 ≤ Nat.sqrt (Nat.log 2 n) :=
    Nat.le_sqrt'.mpr (Nat.le_log_of_pow_le (by decide) hn)
  let k := Nat.sqrt (Nat.log 2 n) - 1
  have hk : L ≤ k := by dsimp only [k]; omega
  have he : k + 1 = Nat.sqrt (Nat.log 2 n) := by dsimp only [k]; omega
  have hlo : 2 ^ ((k + 1) ^ 2) ≤ n := by
    rw [he]
    exact Nat.pow_le_of_le_log hn0 (Nat.sqrt_le' _)
  have hhi : n ≤ 2 ^ ((k + 2) ^ 2) := by
    have h : k + 2 = Nat.succ (Nat.sqrt (Nat.log 2 n)) := by omega
    rw [h]
    exact (Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_sqrt' _)).le
  obtain ⟨u, hu, hu', hgood⟩ := good k ((le_max_left _ _).trans hk)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, ← pow_mul]
  calc
    n ^ (A * 2) ≤ (2 ^ ((k + 2) ^ 2)) ^ (A * 2) := Nat.pow_le_pow_left hhi _
    _ ≤ (2 ^ (k ^ 2)) ^ B := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (gap_bound A B k ((le_max_right _ _).trans hk) hB)
    _ ≤ u ^ B := Nat.pow_le_pow_left hu _
    _ ≤ f u ^ (D * 2) := hgood
    _ ≤ f n ^ (D * 2) := Nat.pow_le_pow_left (hf (hu'.trans hlo)) _

theorem extra_precision {t m d : ℕ} (ht : 2 ≤ t) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    2 * (t * m * d - m - d) + 1 ≤ t * (2 * m) * d - 2 * m - d := by
  have htm : m + d ≤ t * m * d := by
    nlinarith only [Nat.mul_le_mul_right (m * d) ht, Nat.mul_le_mul_right d hm,
      Nat.mul_le_mul_left m hd]
  rw [show t * (2 * m) * d = 2 * (t * m * d) by ring]
  omega

theorem main : H1 → H2 → OMA.R_Erdos1158_erdos_1158_R1_H3_R1.H2 := by
  intro h1 h2 t r ht hr htr m hm
  obtain ⟨K, hK⟩ := h1 t r ht hr htr (2 * m) (by omega)
  have hd : 1 ≤ r ^ (t - 1) := Nat.one_le_pow _ _ (by omega)
  apply interpolate _ (h2 t r) _ _ _ (extra_precision ht hm hd) K
  intro k hk
  obtain ⟨u, hu, hu', G, hG, hf, he⟩ := hK k hk
  refine ⟨u, hu, hu', ?_⟩
  rw [show m * r ^ (t - 1) * 2 = 2 * m * r ^ (t - 1) by ring]
  exact he.trans (Nat.pow_le_pow_left (family_le hG hf) _)

theorem converse (h : OMA.R_Erdos1158_erdos_1158_R1_H3_R1.H2) : H1 := by
  intro t r ht hr htr m hm
  obtain ⟨N, hN⟩ := h t r ht hr htr m hm
  refine ⟨N, fun k hk => ?_⟩
  let u := 2 ^ (k ^ 2)
  have hu : N ≤ u :=
    hk.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) k).trans Nat.lt_two_pow_self.le)
  obtain ⟨G, hG, hf, he⟩ := attained t r u (by omega)
  refine ⟨u, le_rfl, Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (by omega) _),
    G, hG, hf, ?_⟩
  rw [← he]
  exact hN u hu

end OMA.R_Erdos1158_erdos_1158_R1_H3_R1_H2_R1

