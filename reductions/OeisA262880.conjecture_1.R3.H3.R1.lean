import OMAReductions.R_OeisA262880_conjecture_1_R3

/-!
# Exact count and positive-count tail criterion

This uses the full Fourier identity discussed in the step notes. The
summands, cutoffs and bands follow @perturbedmuffin's parent reduction.
H1 tests the sign at zeros. H2 only asks for an eventual one-sided
bound for each pair on the support of the count. H3 is finite character
orthogonality with no wraparound, including the case of a nonzero count.
-/
-- Credit: @ihor-sokoliuk

open Finset Filter
open scoped Classical

namespace OMA.R_OeisA262880_conjecture_1_R3_H3_R1

/-- A zero representation count at any index in range forces a sign check. -/
def H1 : Prop :=
  let I := fun (n : ℕ) (f : ℕ → ℕ) (s : ℕ) => (Icc s n).filter fun x => f x ≤ n
  let R := fun (bc : ℕ × ℕ) (n : ℕ) =>
    ∑ w ∈ I n Nat.triangular 1, ∑ x ∈ I n (fun i => i ^ 3) 0,
    ∑ y ∈ I n (fun i => bc.1 * i ^ 3) 0, ∑ z ∈ I n (fun i => bc.2 * i ^ 3) 0,
      if Nat.triangular w + x ^ 3 + bc.1 * y ^ 3 + bc.2 * z ^ 3 = n then (1 : ℕ) else 0
  let E := fun (n : ℕ) (f : ℕ → ℕ) (s : ℕ) (j : ZMod (4 * n + 1)) =>
    ∑ x ∈ I n f s, ZMod.stdAddChar ((f x : ZMod (4 * n + 1)) * j)
  let F := fun (bc : ℕ × ℕ) (n : ℕ) (j : ZMod (4 * n + 1)) =>
    E n Nat.triangular 1 j * E n (fun i => i ^ 3) 0 j *
    E n (fun i => bc.1 * i ^ 3) 0 j * E n (fun i => bc.2 * i ^ 3) 0 j *
    ZMod.stdAddChar (-((n : ZMod (4 * n + 1)) * j))
  let A := fun n : ℕ => univ.filter fun j : ZMod (4 * n + 1) =>
    ∃ q ∈ Icc 1 (Nat.log 2 n), ∃ a ∈ range (q + 1),
      Int.natAbs (((j.val * q : ℕ) : ℤ) - ((a * (4 * n + 1) : ℕ) : ℤ)) * n ≤
        Nat.log 2 n * (4 * n + 1)
  let M := fun (bc : ℕ × ℕ) (n : ℕ) => (∑ j ∈ A n, F bc n j).re
  ∀ bc ∈ OeisA262880.pairs1, ∀ n : ℕ, 60 < n → R bc n = 0 → M bc n ≤ 0

/-- Each pair may use its own real constant and exceptional prefix. -/
def H2 : Prop :=
  let I := fun (n : ℕ) (f : ℕ → ℕ) (s : ℕ) => (Icc s n).filter fun x => f x ≤ n
  let R := fun (bc : ℕ × ℕ) (n : ℕ) =>
    ∑ w ∈ I n Nat.triangular 1, ∑ x ∈ I n (fun i => i ^ 3) 0,
    ∑ y ∈ I n (fun i => bc.1 * i ^ 3) 0, ∑ z ∈ I n (fun i => bc.2 * i ^ 3) 0,
      if Nat.triangular w + x ^ 3 + bc.1 * y ^ 3 + bc.2 * z ^ 3 = n then (1 : ℕ) else 0
  let E := fun (n : ℕ) (f : ℕ → ℕ) (s : ℕ) (j : ZMod (4 * n + 1)) =>
    ∑ x ∈ I n f s, ZMod.stdAddChar ((f x : ZMod (4 * n + 1)) * j)
  let F := fun (bc : ℕ × ℕ) (n : ℕ) (j : ZMod (4 * n + 1)) =>
    E n Nat.triangular 1 j * E n (fun i => i ^ 3) 0 j *
    E n (fun i => bc.1 * i ^ 3) 0 j * E n (fun i => bc.2 * i ^ 3) 0 j *
    ZMod.stdAddChar (-((n : ZMod (4 * n + 1)) * j))
  let A := fun n : ℕ => univ.filter fun j : ZMod (4 * n + 1) =>
    ∃ q ∈ Icc 1 (Nat.log 2 n), ∃ a ∈ range (q + 1),
      Int.natAbs (((j.val * q : ℕ) : ℤ) - ((a * (4 * n + 1) : ℕ) : ℤ)) * n ≤
        Nat.log 2 n * (4 * n + 1)
  let M := fun (bc : ℕ × ℕ) (n : ℕ) => (∑ j ∈ A n, F bc n j).re
  ∀ bc ∈ OeisA262880.pairs1, ∃ B : ℝ, ∀ᶠ n in atTop, 0 < R bc n →
    M bc n ≤ B * (((4 * n + 1) * R bc n : ℕ) : ℝ)

/-- The full unnormalized sum is the modulus times the exact count. -/
def H3 : Prop :=
  let I := fun (n : ℕ) (f : ℕ → ℕ) (s : ℕ) => (Icc s n).filter fun x => f x ≤ n
  let R := fun (bc : ℕ × ℕ) (n : ℕ) =>
    ∑ w ∈ I n Nat.triangular 1, ∑ x ∈ I n (fun i => i ^ 3) 0,
    ∑ y ∈ I n (fun i => bc.1 * i ^ 3) 0, ∑ z ∈ I n (fun i => bc.2 * i ^ 3) 0,
      if Nat.triangular w + x ^ 3 + bc.1 * y ^ 3 + bc.2 * z ^ 3 = n then (1 : ℕ) else 0
  let E := fun (n : ℕ) (f : ℕ → ℕ) (s : ℕ) (j : ZMod (4 * n + 1)) =>
    ∑ x ∈ I n f s, ZMod.stdAddChar ((f x : ZMod (4 * n + 1)) * j)
  let F := fun (bc : ℕ × ℕ) (n : ℕ) (j : ZMod (4 * n + 1)) =>
    E n Nat.triangular 1 j * E n (fun i => i ^ 3) 0 j *
    E n (fun i => bc.1 * i ^ 3) 0 j * E n (fun i => bc.2 * i ^ 3) 0 j *
    ZMod.stdAddChar (-((n : ZMod (4 * n + 1)) * j))
  ∀ bc : ℕ × ℕ, ∀ n : ℕ, (∑ j : ZMod (4 * n + 1), F bc n j) =
    (((4 * n + 1) * R bc n : ℕ) : ℂ)

theorem uniform_iff {α : Type} (s : Finset α) (M N : α → ℕ → ℝ) (R : α → ℕ → ℕ)
    (total : ∀ i n, M i n + N i n = (((4 * n + 1) * R i n : ℕ) : ℝ)) :
    (∃ C : ℕ, ∀ i ∈ s, ∀ n : ℕ, 60 < n →
      -(C : ℝ) * M i n ≤ ((C : ℝ) + 1) * N i n) ↔
    (∀ i ∈ s, ∀ n : ℕ, 60 < n → R i n = 0 → M i n ≤ 0) ∧
    (∀ i ∈ s, ∃ B : ℝ, ∀ᶠ n in atTop, 0 < R i n →
      M i n ≤ B * (((4 * n + 1) * R i n : ℕ) : ℝ)) := by
  let W := fun i n => (((4 * n + 1) * R i n : ℕ) : ℝ)
  have adjust (C : ℕ) (i : α) (n : ℕ) :
      -(C : ℝ) * M i n ≤ ((C : ℝ) + 1) * N i n ↔
      M i n ≤ ((C : ℝ) + 1) * W i n := by
    dsimp only [W]
    rw [← total i n]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨C, hC⟩
    constructor
    · intro i hi n hn hzero
      have h := (adjust C i n).mp (hC i hi n hn)
      simpa only [W, hzero, mul_zero, Nat.cast_zero] using h
    · intro i hi
      refine ⟨(C : ℝ) + 1, ?_⟩
      filter_upwards [eventually_gt_atTop 60] with n hn
      exact fun _ => (adjust C i n).mp (hC i hi n hn)
  rintro ⟨hz, hb⟩
  have hall : ∀ᶠ C : ℕ in atTop, ∀ i ∈ s, ∀ n : ℕ, 60 < n →
      M i n ≤ ((C : ℝ) + 1) * W i n := by
    apply (eventually_all_finset s).mpr
    intro i hi
    obtain ⟨B, hB⟩ := hb i hi
    obtain ⟨k, hk⟩ := eventually_atTop.1 hB
    obtain ⟨b, hbb⟩ := exists_nat_ge B
    have hprefix : ∀ᶠ C : ℕ in atTop, ∀ n ∈ range k, 0 < R i n →
        M i n ≤ ((C : ℝ) + 1) * W i n := by
      apply (eventually_all_finset (range k)).mpr
      intro n _
      obtain ⟨c, hc⟩ := exists_nat_ge (M i n)
      filter_upwards [eventually_ge_atTop c] with C hC
      intro hpos
      have h1 : (1 : ℝ) ≤ W i n := by
        dsimp only [W]
        exact_mod_cast (show 0 < (4 * n + 1) * R i n by positivity)
      have hle : (c : ℝ) ≤ C := by exact_mod_cast hC
      exact hc.trans ((show (c : ℝ) ≤ (C : ℝ) + 1 by linarith).trans
        (le_mul_of_one_le_right (by positivity) h1))
    filter_upwards [hprefix, eventually_ge_atTop b] with C hC hbC
    intro n hn
    by_cases hzero : R i n = 0
    · simpa only [W, hzero, mul_zero, Nat.cast_zero] using hz i hi n hn hzero
    have hpos := Nat.pos_of_ne_zero hzero
    rcases lt_or_ge n k with hnk | hnk
    · exact hC n (mem_range.mpr hnk) hpos
    have hle : (b : ℝ) ≤ C := by exact_mod_cast hbC
    exact (hk n hnk hpos).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  obtain ⟨C, hC⟩ := hall.exists
  exact ⟨C, fun i hi n hn => (adjust C i n).mpr (hC i hi n hn)⟩

theorem criteria (h3 : H3) :
    OMA.R_OeisA262880_conjecture_1_R3.H3 ↔ H1 ∧ H2 := by
  let I := fun (n : ℕ) (f : ℕ → ℕ) (s : ℕ) => (Icc s n).filter fun x => f x ≤ n
  let R := fun (bc : ℕ × ℕ) (n : ℕ) =>
    ∑ w ∈ I n Nat.triangular 1, ∑ x ∈ I n (fun i => i ^ 3) 0,
    ∑ y ∈ I n (fun i => bc.1 * i ^ 3) 0, ∑ z ∈ I n (fun i => bc.2 * i ^ 3) 0,
      if Nat.triangular w + x ^ 3 + bc.1 * y ^ 3 + bc.2 * z ^ 3 = n then (1 : ℕ) else 0
  let E := fun (n : ℕ) (f : ℕ → ℕ) (s : ℕ) (j : ZMod (4 * n + 1)) =>
    ∑ x ∈ I n f s, ZMod.stdAddChar ((f x : ZMod (4 * n + 1)) * j)
  let F := fun (bc : ℕ × ℕ) (n : ℕ) (j : ZMod (4 * n + 1)) =>
    E n Nat.triangular 1 j * E n (fun i => i ^ 3) 0 j *
    E n (fun i => bc.1 * i ^ 3) 0 j * E n (fun i => bc.2 * i ^ 3) 0 j *
    ZMod.stdAddChar (-((n : ZMod (4 * n + 1)) * j))
  let A := fun n : ℕ => univ.filter fun j : ZMod (4 * n + 1) =>
    ∃ q ∈ Icc 1 (Nat.log 2 n), ∃ a ∈ range (q + 1),
      Int.natAbs (((j.val * q : ℕ) : ℤ) - ((a * (4 * n + 1) : ℕ) : ℤ)) * n ≤
        Nat.log 2 n * (4 * n + 1)
  let M := fun (bc : ℕ × ℕ) (n : ℕ) => (∑ j ∈ A n, F bc n j).re
  let N := fun (bc : ℕ × ℕ) (n : ℕ) => (∑ j ∈ (A n)ᶜ, F bc n j).re
  have ht (bc : ℕ × ℕ) (n : ℕ) : M bc n + N bc n = (((4 * n + 1) * R bc n : ℕ) : ℝ) := by
    have he : (∑ j : ZMod (4 * n + 1), F bc n j) =
        (((4 * n + 1) * R bc n : ℕ) : ℂ) := h3 bc n
    rw [← sum_add_sum_compl (A n)] at he
    have hr := congrArg Complex.re he
    rw [Complex.add_re, Complex.natCast_re] at hr
    exact hr
  change (∃ C : ℕ, ∀ bc ∈ OeisA262880.pairs1, ∀ n : ℕ, 60 < n →
    -(C : ℝ) * M bc n ≤ ((C : ℝ) + 1) * N bc n) ↔ _
  exact uniform_iff OeisA262880.pairs1 M N R ht

theorem main : H1 → H2 → H3 → OMA.R_OeisA262880_conjecture_1_R3.H3 :=
  fun h1 h2 h3 => (criteria h3).mpr ⟨h1, h2⟩

end OMA.R_OeisA262880_conjecture_1_R3_H3_R1

