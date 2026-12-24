import OMAReductions.R_Erdos1109_erdos_1109_R1_H2_R1

-- Credit: @ihor-sokoliuk

/-! # Exact local orientations for squarefree sumsets

A key (p,u) has 0 < 2u < p². A bit chooses u if set and its negative if clear.
Self-negative residues have no key and cannot pass either strict comparison.
-/

open Finset Erdos1109
open scoped Pointwise

namespace OMA.R_Erdos1109_erdos_1109_R1_H2_R1_H2_R2

/-- Extend any admissible set, with arbitrary prescribed bits D on untouched pairs. -/
def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Icc 1 N → (∀ n ∈ A + A, Squarefree n) →
    let P := ((Icc 2 (Nat.sqrt (2 * N))).filter Nat.Prime)
    let K := ((P ×ˢ Icc 1 N).filter fun q => 2 * q.2 < q.1 ^ 2)
    ∀ D : Finset (ℕ × ℕ), ∃ B ⊆ K,
      A ⊆ ((Icc 1 N).filter fun x =>
        ∀ p ∈ P, let r := (x : ZMod (p ^ 2))
                 (r.val < (-r).val ∧ (p, r.val) ∈ B) ∨
                 ((-r).val < r.val ∧ (p, (-r).val) ∉ B)) ∧
      ∀ q ∈ K, (∀ x ∈ A, (x : ZMod (q.1 ^ 2)).val ≠ q.2 ∧
        (-(x : ZMod (q.1 ^ 2))).val ≠ q.2) → (q ∈ B ↔ q ∈ D)

/-- A constant-one bound uniform over all assignments of the finite prime-square bits. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let P := ((Icc 2 (Nat.sqrt (2 * N))).filter Nat.Prime)
    let K := ((P ×ˢ Icc 1 N).filter fun q => 2 * q.2 < q.1 ^ 2)
    ∀ B ⊆ K, ((Icc 1 N).filter fun x =>
        ∀ p ∈ P, let r := (x : ZMod (p ^ 2))
                 (r.val < (-r).val ∧ (p, r.val) ∈ B) ∨
                 ((-r).val < r.val ∧ (p, (-r).val) ∉ B)).card ^ m ≤ N

/-- Exactly one side of each non-fixed orbit passes the local comparison. -/
lemma one_side (p : ℕ) [NeZero (p ^ 2)] (B : Finset (ℕ × ℕ)) (r : ZMod (p ^ 2)) :
    let pass := fun a : ZMod (p ^ 2) =>
      (a.val < (-a).val ∧ (p, a.val) ∈ B) ∨ ((-a).val < a.val ∧ (p, (-a).val) ∉ B)
    (pass r ∨ pass (-r)) ↔ r ≠ -r := by
  dsimp only
  rw [neg_neg]
  have hv : r.val = (-r).val ↔ r = -r := (ZMod.val_injective (p ^ 2)).eq_iff
  rw [Ne, ← hv]
  by_cases h : (p, r.val) ∈ B <;> by_cases k : (p, (-r).val) ∈ B <;> simp [h, k] <;> omega

lemma excluded (p : ℕ) (B : Finset (ℕ × ℕ)) (r : ZMod (p ^ 2))
    (h : (r.val < (-r).val ∧ (p, r.val) ∈ B) ∨
      ((-r).val < r.val ∧ (p, (-r).val) ∉ B)) :
    ¬ (((-r).val < (- -r).val ∧ (p, (-r).val) ∈ B) ∨
      ((- -r).val < (-r).val ∧ (p, (- -r).val) ∉ B)) := by
  rw [neg_neg]
  intro hn
  rcases h with h | h <;> rcases hn with hn | hn <;> first | omega | tauto

/-- For the modulus four the single bit chooses precisely the class 1 or 3. -/
lemma four (B : Finset (ℕ × ℕ)) (r : ZMod 4) :
    ((r.val < (-r).val ∧ (2, r.val) ∈ B) ∨ ((-r).val < r.val ∧ (2, (-r).val) ∉ B)) ↔
    r = (if (2, 1) ∈ B then 1 else 3) := by
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
    have : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    exact this r
  rcases hr with rfl | rfl | rfl | rfl <;> split <;>
    simp_all +decide [show (1 : ZMod 4).val = 1 by rfl, show (2 : ZMod 4).val = 2 by rfl,
      show (3 : ZMod 4).val = 3 by rfl, show (-(1 : ZMod 4)).val = 3 by rfl,
      show (-(2 : ZMod 4)).val = 2 by rfl, show (-(3 : ZMod 4)).val = 1 by rfl]

/-- Divisibility by p² is exactly opposition in ZMod (p²). -/
lemma opposite_iff (x y p : ℕ) :
    (x : ZMod (p ^ 2)) = -(y : ZMod (p ^ 2)) ↔ p * p ∣ x + y := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, pow_two]

/-- Every assignment gives an admissible sumset. Primes with p² > 2N cannot
contribute, since all summands lie in the positive interval. -/
lemma sound (N : ℕ) (B : Finset (ℕ × ℕ)) :
    let P := ((Icc 2 (Nat.sqrt (2 * N))).filter Nat.Prime)
    let S := ((Icc 1 N).filter fun x =>
        ∀ p ∈ P, let r := (x : ZMod (p ^ 2))
                 (r.val < (-r).val ∧ (p, r.val) ∈ B) ∨
                 ((-r).val < r.val ∧ (p, (-r).val) ∉ B))
    ∀ z ∈ S + S, Squarefree z := by
  intro P S z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨hxi, hxp⟩ := mem_filter.mp hx
  obtain ⟨hyi, hyp⟩ := mem_filter.mp hy
  obtain ⟨hx1, hxN⟩ := mem_Icc.mp hxi
  obtain ⟨hy1, hyN⟩ := mem_Icc.mp hyi
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  have hs : p ^ 2 ≤ 2 * N := by
    rw [pow_two]
    exact (Nat.le_of_dvd (by omega : 0 < x + y) hd).trans (by omega)
  have hm : p ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, Nat.le_sqrt'.mpr hs⟩, hp⟩
  have hx' := hxp p hm
  dsimp only at hx'
  rw [(opposite_iff x y p).mpr hd] at hx'
  exact excluded p B _ (hyp p hm) hx'

lemma count_le (N : ℕ) (B : Finset (ℕ × ℕ)) :
    let P := ((Icc 2 (Nat.sqrt (2 * N))).filter Nat.Prime)
    ((Icc 1 N).filter fun x =>
        ∀ p ∈ P, let r := (x : ZMod (p ^ 2))
                 (r.val < (-r).val ∧ (p, r.val) ∈ B) ∨
                 ((-r).val < r.val ∧ (p, (-r).val) ∉ B)).card ≤ f N := by
  intro P
  unfold f
  apply le_csSup
  · refine ⟨(Icc 1 N).card, ?_⟩
    rintro k ⟨A, hA, _, rfl⟩
    exact card_le_card hA
  · exact ⟨_, filter_subset _ _, sound N B, rfl⟩

/-- Exact finite maximum, also for N=0. -/
lemma exact_max (extn : H1) (N : ℕ) :
    let P := ((Icc 2 (Nat.sqrt (2 * N))).filter Nat.Prime)
    let K := ((P ×ˢ Icc 1 N).filter fun q => 2 * q.2 < q.1 ^ 2)
    f N = K.powerset.sup (fun B => ((Icc 1 N).filter fun x =>
        ∀ p ∈ P, let r := (x : ZMod (p ^ 2))
                 (r.val < (-r).val ∧ (p, r.val) ∈ B) ∨
                 ((-r).val < r.val ∧ (p, (-r).val) ∉ B)).card) := by
  intro P K
  apply le_antisymm
  · unfold f
    apply csSup_le
    · exact ⟨0, ∅, by simp⟩
    rintro k ⟨A, hA, hs, rfl⟩
    obtain ⟨B, hB, hsub, _⟩ := extn N A hA hs ∅
    exact Finset.le_sup_of_le (mem_powerset.mpr hB) (card_le_card hsub)
  · exact Finset.sup_le_iff.mpr fun B _ => count_le N B

/-- In particular, the maximizing assignment is attained, without passing to a limit. -/
lemma attains (extn : H1) (N : ℕ) :
    let P := ((Icc 2 (Nat.sqrt (2 * N))).filter Nat.Prime)
    let K := ((P ×ˢ Icc 1 N).filter fun q => 2 * q.2 < q.1 ^ 2)
    ∃ B ⊆ K, f N = ((Icc 1 N).filter fun x =>
        ∀ p ∈ P, let r := (x : ZMod (p ^ 2))
                 (r.val < (-r).val ∧ (p, r.val) ∈ B) ∨
                 ((-r).val < r.val ∧ (p, (-r).val) ∉ B)).card := by
  intro P K
  have hm : K.powerset.Nonempty := ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  let count : Finset (ℕ × ℕ) → ℕ := fun B =>
    ((Icc 1 N).filter fun x =>
        ∀ p ∈ P, let r := (x : ZMod (p ^ 2))
                 (r.val < (-r).val ∧ (p, r.val) ∈ B) ∨
                 ((-r).val < r.val ∧ (p, (-r).val) ∉ B)).card
  obtain ⟨B, hB, h⟩ := Finset.exists_mem_eq_sup K.powerset hm count
  exact ⟨B, mem_powerset.mp hB, (exact_max extn N).trans h⟩

/-- An admissible set of maximum size is itself the entire survivor set for
every prescribed assignment on the residue pairs that it misses. -/
lemma tight (extn : H1) (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N)
    (hs : ∀ n ∈ A + A, Squarefree n) (hmax : A.card = f N) (D : Finset (ℕ × ℕ)) :
    let P := ((Icc 2 (Nat.sqrt (2 * N))).filter Nat.Prime)
    let K := ((P ×ˢ Icc 1 N).filter fun q => 2 * q.2 < q.1 ^ 2)
    ∃ B ⊆ K, A = ((Icc 1 N).filter fun x =>
        ∀ p ∈ P, let r := (x : ZMod (p ^ 2))
                 (r.val < (-r).val ∧ (p, r.val) ∈ B) ∨
                 ((-r).val < r.val ∧ (p, (-r).val) ∉ B)) ∧
      ∀ q ∈ K, (∀ x ∈ A, (x : ZMod (q.1 ^ 2)).val ≠ q.2 ∧
        (-(x : ZMod (q.1 ^ 2))).val ≠ q.2) → (q ∈ B ↔ q ∈ D) := by
  obtain ⟨B, hB, hsub, hD⟩ := extn N A hA hs D
  exact ⟨B, hB, eq_of_subset_of_card_le hsub ((count_le N B).trans_eq hmax.symm), hD⟩

/-- Passing to twice the exponent absorbs the multiplicative constant uniformly. -/
lemma necessary (bound : OMA.R_Erdos1109_erdos_1109_R1_H2_R1.H2) : H2 := by
  intro m hm
  obtain ⟨C, N₀, _, hb⟩ := bound (m * 2) (by omega)
  refine ⟨max C N₀, ?_⟩
  intro N hn P K B _
  have h : (f N ^ m) ^ 2 ≤ N ^ 2 := by
    rw [← pow_mul, pow_two N]
    exact (hb N (by omega)).trans (Nat.mul_le_mul_right N (by omega))
  have hpow : f N ^ m ≤ N := by nlinarith
  exact (Nat.pow_le_pow_left (count_le N B) m).trans hpow

theorem main : H1 → H2 → OMA.R_Erdos1109_erdos_1109_R1_H2_R1.H2 := by
  intro extn bound m hm
  obtain ⟨N₀, hb⟩ := bound m hm
  refine ⟨1, N₀, le_rfl, ?_⟩
  intro N hn
  obtain ⟨B, hB, he⟩ := attains extn N
  rw [one_mul, he]
  exact hb N hn B hB

end OMA.R_Erdos1109_erdos_1109_R1_H2_R1_H2_R2
