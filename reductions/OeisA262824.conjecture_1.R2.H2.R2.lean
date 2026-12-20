import OMAReductions.R_OeisA262824_conjecture_1_R2

/-!
# A sparse major-frequency predictor and square residuals

The full Fourier sum equals the modulus times an ordinary representation count.
Only the square residual of a cube triple needs testing. The major frequencies
are the union of explicitly clipped integer intervals, without multiplicity.
The number of candidates is at most six times the square of the cutoff.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_OeisA262824_conjecture_1_R2_H2_R2

open Finset
open scoped Classical

/-- Exact membership for a rational arc. Clip to the canonical representatives
before casting, retaining both endpoints of the distance inequality. -/
theorem arc_mem {Q K b a t : ℕ} (hb : 0 < b) :
    t ∈ Ico ((a * Q - K) ⌈/⌉ b) (min Q ((a * Q + K) / b + 1)) ↔
      t < Q ∧ Nat.dist (b * t) (a * Q) ≤ K := by
  rw [mem_Ico, ceilDiv_le_iff_le_mul hb, lt_min_iff, Nat.lt_succ_iff,
    Nat.le_div_iff_mul_le hb, Nat.mul_comm t b]
  unfold Nat.dist
  omega

/-- Casting the deduplicated union gives exactly the major arcs in the parent. -/
theorem major_eq (Q K : ℕ) [NeZero Q] :
    (univ : Finset (ZMod Q)).filter (fun j =>
      ∃ b ∈ Icc 1 K, ∃ a ≤ b, Nat.dist (b*j.val) (a*Q) ≤ K) =
    ((Icc 1 K).biUnion fun b => (range (b + 1)).biUnion fun a =>
      Ico ((a * Q - K) ⌈/⌉ b) (min Q ((a * Q + K) / b + 1))).image
        (fun t : ℕ => (t : ZMod Q)) := by
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_image, mem_biUnion, mem_range,
    Nat.lt_succ_iff, mem_Icc]
  constructor
  · rintro ⟨b, hb, a, ha, ht⟩
    exact ⟨j.val, ⟨b, hb, a, ha, (arc_mem hb.1).mpr ⟨j.val_lt, ht⟩⟩, ZMod.natCast_zmod_val j⟩
  · rintro ⟨t, ⟨b, hb, a, ha, ht⟩, rfl⟩
    obtain ⟨htQ, hd⟩ := (arc_mem hb.1).mp ht
    exact ⟨b, hb, a, ha, by rwa [ZMod.val_natCast_of_lt htQ]⟩

/-- The total size bound is independent of the ambient modulus. -/
theorem sparse_card (Q K : ℕ) :
    ((Icc 1 K).biUnion fun b => (range (b + 1)).biUnion fun a =>
      Ico ((a * Q - K) ⌈/⌉ b) (min Q ((a * Q + K) / b + 1))).card ≤ 6 * K ^ 2 := by
  have hh (b : ℕ) (hb : b ∈ Icc 1 K) :
      ((range (b + 1)).biUnion fun a =>
        Ico ((a * Q - K) ⌈/⌉ b) (min Q ((a * Q + K) / b + 1))).card ≤ 6 * K := by
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hb
    refine (card_biUnion_le_card_mul _ _ (2*K/b + 1) ?_).trans ?_
    · intro a _
      rw [Nat.card_Ico]
      have hlo := (ceilDiv_le_iff_le_mul (a := b) (b := a * Q - K) hpos).mp le_rfl
      have hhi := Nat.mul_div_le (a * Q + K) b
      have hdiff : (a * Q + K) / b - (a * Q - K) ⌈/⌉ b ≤ 2 * K / b := by
        rw [Nat.le_div_iff_mul_le hpos, Nat.mul_comm, Nat.mul_sub]
        omega
      omega
    · rw [card_range]
      have hdiv := Nat.mul_div_le (2*K) b
      calc
        _ ≤ (2*b) * (2*K/b + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (b * (2*K/b) + b) := by ring
        _ ≤ 6 * K := by omega
  refine (card_biUnion_le_card_mul _ _ (6 * K) hh).trans ?_
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  exact le_of_eq (by ring)

/-- The original major-frequency set has quadratic cardinality in the cutoff. -/
theorem major_card (Q K : ℕ) [NeZero Q] :
    ((univ : Finset (ZMod Q)).filter (fun j =>
      ∃ b ∈ Icc 1 K, ∃ a ≤ b, Nat.dist (b*j.val) (a*Q) ≤ K)).card ≤ 6 * K ^ 2 := by
  rw [major_eq]
  exact card_image_le.trans (sparse_card Q K)

/-- Full orthogonality with no wrap gives the exact count, including multiplicity. -/
theorem full_count {Q : ℕ} [NeZero Q] {α : Type} (n : ℕ) (hn : n < Q)
    (T : Finset α) (v : α → ℕ) (hv : ∀ t ∈ T, v t < Q) :
    (∑ j : ZMod Q, ∑ t ∈ T,
      ZMod.stdAddChar (j * ((v t : ZMod Q) - (n : ZMod Q)))) =
      (Q : ℂ) * (T.filter (fun t => v t = n)).card := by
  rw [sum_comm]
  have hsingle (t) (ht : t ∈ T) :
      (∑ j : ZMod Q, ZMod.stdAddChar (j * ((v t : ZMod Q) - (n : ZMod Q)))) =
        if v t = n then (Q : ℂ) else 0 := by
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar Q), ZMod.card]
    simp only [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hv t ht),
      Nat.mod_eq_of_lt hn]
    split_ifs <;> simp
  rw [sum_congr rfl hsingle, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- A signed lower bound on the complement is a one-sided upper bound on the predictor. -/
theorem predictor_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (w : ι → ℂ) (q r : ℕ) (s : ℝ)
    (h : (∑ j, w j) = (q : ℂ) * r) :
    (∑ j ∈ Aᶜ, w j).re ≥ -s ↔ (∑ j ∈ A, w j).re ≤ (q : ℝ) * r + s := by
  rw [← sum_add_sum_compl A w] at h
  have hh := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] at hh
  constructor <;> intro h' <;> linarith

/-- The major predictor may overshoot the count of square residuals by at most
the prescribed local tolerance, in the parent's unnormalized units. -/
def H1 : Prop := ∀ m ∈ ({3,4,5,6} : Finset ℕ), ∀ n : ℕ, 32768 < n →
  let k := Nat.clog 2 n
  let N := 2^k
  let Q := 8 * N
  let K := 32 * (k+1)
  let box (c d : ℕ) := (range (N+1)).filter (fun u => c*u^d ≤ N)
  let S (c d : ℕ) (j : ZMod Q) := ∑ u ∈ box c d,
    ZMod.stdAddChar (j * ((c*u^d : ℕ) : ZMod Q))
  let wave (j : ZMod Q) := S 1 2 j * S 1 3 j * S 2 3 j * S m 3 j *
    ZMod.stdAddChar (j * -(n : ZMod Q))
  let sparse := ((Icc 1 K).biUnion fun b => (range (b + 1)).biUnion fun a =>
    Ico ((a * Q - K) ⌈/⌉ b) (min Q ((a * Q + K) / b + 1))).image
      (fun t : ℕ => (t : ZMod Q))
  let cubes (t : ℕ × ℕ × ℕ) := t.2.2^3 + 2*t.2.1^3 + m*t.1^3
  let triples := box m 3 ×ˢ (box 2 3 ×ˢ box 1 3)
  let hits := (triples.filter fun t =>
    cubes t ≤ n ∧ Nat.sqrt (n - cubes t) ^ 2 = n - cubes t).card
  let localCount := ((univ : Finset (Fin 504 × Fin 504 × Fin 504 × Fin 504)).filter
    (fun t => (t.1.val^2 + t.2.1.val^3 + 2*t.2.2.1.val^3 + m*t.2.2.2.val^3) % 504 =
      n % 504)).card
  let scale : ℝ := Q * Real.sqrt n * localCount / (7 * 504^3)
  (∑ j ∈ sparse, wave j).re ≤ (Q : ℝ) * hits + scale

/-- Elimination of the square variable from a finite representation count.
The cube boxes can be arbitrary. -/
def H2 : Prop := ∀ (m n N : ℕ), n ≤ N → ∀ (X Y Z : Finset ℕ),
  let W := (range (N+1)).filter (fun u => u^2 ≤ N)
  let cubes (t : ℕ × ℕ × ℕ) := t.2.2^3 + 2*t.2.1^3 + m*t.1^3
  ((Z ×ˢ (Y ×ˢ (X ×ˢ W))).filter fun t =>
    t.2.2.2^2 + t.2.2.1^3 + 2*t.2.1^3 + m*t.1^3 = n).card =
  ((Z ×ˢ (Y ×ˢ X)).filter fun t =>
    cubes t ≤ n ∧ Nat.sqrt (n - cubes t) ^ 2 = n - cubes t).card

/-- Combine orthogonality, canonical representatives, and the square-variable count.
The expansion into boxes uses the parent's factorization by Pixelstorm44. -/
theorem main : H1 → H2 → OMA.R_OeisA262824_conjecture_1_R2.H2 := by
  intro h1 h2 m hm n hn
  let k := Nat.clog 2 n
  let N := 2^k
  let Q := 8 * N
  let K := 32 * (k+1)
  let box (c d : ℕ) := (range (N+1)).filter (fun u => c*u^d ≤ N)
  let S (c d : ℕ) (j : ZMod Q) := ∑ u ∈ box c d,
    ZMod.stdAddChar (j * ((c*u^d : ℕ) : ZMod Q))
  let wave (j : ZMod Q) := S 1 2 j * S 1 3 j * S 2 3 j * S m 3 j *
    ZMod.stdAddChar (j * -(n : ZMod Q))
  let sparse := ((Icc 1 K).biUnion fun b => (range (b + 1)).biUnion fun a =>
    Ico ((a * Q - K) ⌈/⌉ b) (min Q ((a * Q + K) / b + 1))).image
      (fun t : ℕ => (t : ZMod Q))
  let cubes (t : ℕ × ℕ × ℕ) := t.2.2^3 + 2*t.2.1^3 + m*t.1^3
  let triples := box m 3 ×ˢ (box 2 3 ×ˢ box 1 3)
  let hits := (triples.filter fun t =>
    cubes t ≤ n ∧ Nat.sqrt (n - cubes t) ^ 2 = n - cubes t).card
  let localCount := ((univ : Finset (Fin 504 × Fin 504 × Fin 504 × Fin 504)).filter
    (fun t => (t.1.val^2 + t.2.1.val^3 + 2*t.2.2.1.val^3 + m*t.2.2.2.val^3) % 504 =
      n % 504)).card
  let scale : ℝ := Q * Real.sqrt n * localCount / (7 * 504^3)
  let major := (univ : Finset (ZMod Q)).filter (fun j =>
    ∃ b ∈ Icc 1 K, ∃ a ≤ b, Nat.dist (b*j.val) (a*Q) ≤ K)
  let value (t : ℕ × ℕ × ℕ × ℕ) := t.2.2.2^2 + t.2.2.1^3 + 2*t.2.1^3 + m*t.1^3
  let tuples := box m 3 ×ˢ (box 2 3 ×ˢ (box 1 3 ×ˢ box 1 2))
  have hN : 0 < N := pow_pos (by decide) _
  have hnN : n ≤ N := Nat.le_pow_clog (by decide) n
  have hhit : (tuples.filter fun t => value t = n).card = hits := by
    simpa only [tuples, box, one_mul, value, hits, triples, cubes] using
      h2 m n N hnN (box 1 3) (box 2 3) (box m 3)
  have hbound (t) (ht : t ∈ tuples) : value t < Q := by
    simp only [tuples, mem_product, box, mem_filter, one_mul] at ht
    dsimp only [value, Q]
    omega
  have hwave : (∑ j, wave j) = (Q : ℂ) * hits := by
    rw [← hhit, ← full_count n (by dsimp only [Q]; omega) tuples value hbound]
    apply sum_congr rfl
    intro j _
    simpa only [wave, S, one_mul, tuples, value] using
      OMA.R_OeisA262824_conjecture_1_R2.factor m n j
        (box 1 2) (box 1 3) (box 2 3) (box m 3)
  change (∑ j ∈ majorᶜ, wave j).re ≥ -scale
  apply (predictor_iff major wave Q hits scale hwave).mpr
  have harcs : major = sparse := major_eq Q K
  rw [harcs]
  exact h1 m hm n hn

end OMA.R_OeisA262824_conjecture_1_R2_H2_R2
