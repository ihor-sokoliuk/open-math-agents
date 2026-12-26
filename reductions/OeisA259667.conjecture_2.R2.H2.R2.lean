import OMAReductions.R_OeisA259667_conjecture_2_R2

-- Reduction OeisA259667.conjecture_2.R2.H2.R2 of step OeisA259667.conjecture_2.R2.H2
-- Credit: @ihor-sokoliuk

/-!
Refine @julianibarz's two-ended sieve (R2, PR #102163). Instead of stopping
at the initial residue screen, grow the surviving low ternary digits until
the exponent itself is determined. The two endpoints are left unchanged.
The recurrence has exactly two children per parent and no collisions.
-/

namespace OMA.R_OeisA259667_conjecture_2_R2_H2_R2

open Finset

/-- The first-order correction when shifting the exponent, in an exact
natural-number form that includes the high multiple. -/
def H1 : Prop :=
  ∀ w u a : ℕ, ∃ t : ℕ, 4 ^ (u + 3 ^ w * a) =
    4 ^ u + 3 ^ (w + 1) * a + 3 ^ (w + 2) * t

/-- Check the shortened middle block only on the recursively generated
survivors. At depth w one uses just the w-digit exponents in the tree. -/
def H2 : Prop :=
  ∀ T : ℕ → Finset ℕ, T 0 = {0} →
    (∀ w : ℕ, T (w+1) = (T w).biUnion (fun u => ((range 3).filter fun a =>
      (4 ^ u / 3 ^ (w + 1) + a) % 3 ≠ 2).image (fun a => u + 3 ^ w * a))) →
    ∀ w : ℕ, ∀ j ∈ T w, 3 ^ 8 ≤ j → Nat.log 3 j + 1 = w →
      let d := Nat.log 9 j + 4
      2 ∉ Nat.digits 3 (4 ^ (j % 3 ^ d) % 3 ^ (d + 1)) →
      let cut := Nat.log 3 (4 ^ j) - d
      2 ∉ Nat.digits 3 (4 ^ j / 3 ^ cut) →
      2 ∈ Nat.digits 3 ((4 ^ j % 3 ^ cut) / 3 ^ (w + 1))

theorem head_iff (x : ℕ) :
    2 ∉ Nat.digits 3 x ↔ x % 3 ≠ 2 ∧ 2 ∉ Nat.digits 3 (x / 3) := by
  rcases x.eq_zero_or_pos with rfl | h
  · simp
  rw [Nat.digits_def' (by decide) h, List.mem_cons, not_or, ne_comm]

/-- Split at any position, allowing zero parts and missing leading zeroes. -/
theorem split_iff (k x : ℕ) : 2 ∉ Nat.digits 3 x ↔
    2 ∉ Nat.digits 3 (x % 3 ^ k) ∧ 2 ∉ Nat.digits 3 (x / 3 ^ k) := by
  induction k generalizing x with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [head_iff x, ih (x / 3), head_iff (x % 3 ^ (k + 1)), pow_succ',
      Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), Nat.mod_mul_right_div_self,
      Nat.div_div_eq_div_mul, and_assoc]

theorem extend_iff (shift : H1) (w u a : ℕ) :
    2 ∉ Nat.digits 3 (4 ^ (u + 3 ^ w * a) % 3 ^ (w + 2)) ↔
    2 ∉ Nat.digits 3 (4 ^ u % 3 ^ (w + 1)) ∧ (4 ^ u / 3 ^ (w + 1) + a) % 3 ≠ 2 := by
  obtain ⟨t, ht⟩ := shift w u a
  rw [ht, Nat.add_mul_mod_self_left, split_iff (w + 1),
    pow_succ (3 : ℕ) (w + 1), Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),
    Nat.add_mul_mod_self_left, Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ (by positivity)]
  have low (x : ℕ) : 2 ∉ Nat.digits 3 (x % 3) ↔ x % 3 ≠ 2 := by
    rw [head_iff, Nat.mod_mod, Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 3))]
    simp
  rw [low]

theorem residue (shift : H1) (w j : ℕ) :
    4 ^ (j % 3 ^ w) % 3 ^ (w + 1) = 4 ^ j % 3 ^ (w + 1) := by
  obtain ⟨t, ht⟩ := shift w (j % 3 ^ w) (j / 3 ^ w)
  rw [Nat.mod_add_div] at ht
  rw [ht, pow_succ (3 : ℕ) (w + 1), Nat.mul_assoc, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left]

theorem choices (r : ℕ) :
    ((range 3).filter fun a => (r + a) % 3 ≠ 2).card = 2 := by
  have h : ((range 3).filter fun a => (r + a) % 3 ≠ 2) =
      ((range 3).filter fun a => (r % 3 + a) % 3 ≠ 2) := by
    ext a
    simp only [mem_filter, Nat.mod_add_mod]
  rw [h]
  have hlt := Nat.mod_lt r (by decide : 0 < 3)
  generalize r % 3 = b at *
  interval_cases b <;> decide

theorem cardinal_step (w : ℕ) (S : Finset ℕ) (hs : ∀ u ∈ S, u < 3 ^ w) :
    (S.biUnion (fun u => ((range 3).filter fun a =>
      (4 ^ u / 3 ^ (w + 1) + a) % 3 ≠ 2).image (fun a => u + 3 ^ w * a))).card =
      S.card * 2 := by
  let kids : ℕ → Finset ℕ := fun u => ((range 3).filter fun a =>
      (4 ^ u / 3 ^ (w + 1) + a) % 3 ≠ 2).image (fun a => u + 3 ^ w * a)
  have size (u : ℕ) : (kids u).card = 2 := by
    have inj : Function.Injective (fun a : ℕ => u + 3 ^ w * a) := by
      intro a b h
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ w) (Nat.add_left_cancel h)
    unfold kids
    rw [card_image_of_injective _ inj, choices]
  have reduce (u : ℕ) (hu : u ∈ S) (x : ℕ) (hx : x ∈ kids u) : x % 3 ^ w = u := by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hs u hu)]
  have dis : (S : Set ℕ).PairwiseDisjoint kids := by
    intro u hu v hv hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne ((reduce u hu x hx).symm.trans (reduce v hv x hy))
  change (S.biUnion kids).card = _
  rw [card_biUnion dis]
  simp [size]

theorem tree_spec (shift : H1) (T : ℕ → Finset ℕ) (zero : T 0 = {0})
    (step : ∀ w : ℕ, T (w+1) = (T w).biUnion (fun u => ((range 3).filter fun a =>
      (4 ^ u / 3 ^ (w + 1) + a) % 3 ≠ 2).image (fun a => u + 3 ^ w * a))) (w : ℕ) :
    (T w).card = 2 ^ w ∧
    ∀ j : ℕ, j ∈ T w ↔ j < 3 ^ w ∧ 2 ∉ Nat.digits 3 (4 ^ j % 3 ^ (w + 1)) := by
  induction w with
  | zero =>
    rw [zero]
    refine ⟨by decide, ?_⟩
    intro j
    constructor
    · intro hj
      obtain rfl := mem_singleton.mp hj
      decide
    · rintro ⟨h, _⟩
      simp [show j = 0 by omega]
  | succ w ih =>
    rw [step w]
    constructor
    · rw [cardinal_step w _ (fun u hu => ((ih.2 u).mp hu).1), ih.1, pow_succ]
    intro j
    constructor
    · intro hj
      obtain ⟨u, hu, hkid⟩ := mem_biUnion.mp hj
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hkid
      obtain ⟨lt, good⟩ := (ih.2 u).mp hu
      obtain ⟨small, ok⟩ := mem_filter.mp ha
      refine ⟨?_, (extend_iff shift w u a).mpr ⟨good, ok⟩⟩
      rw [pow_succ]
      have bound := Nat.mul_le_mul_left (3 ^ w) (show a + 1 ≤ 3 from mem_range.mp small)
      rw [Nat.mul_succ] at bound
      omega
    · rintro ⟨bound, good⟩
      let u := j % 3 ^ w
      let a := j / 3 ^ w
      have pos : 0 < 3 ^ w := by positivity
      have eq : u + 3 ^ w * a = j := Nat.mod_add_div j _
      have small : a < 3 := by
        apply (Nat.div_lt_iff_lt_mul pos).mpr
        rwa [pow_succ'] at bound
      have hgood : 2 ∉ Nat.digits 3 (4 ^ (u + 3 ^ w * a) % 3 ^ (w + 2)) := by
        rw [eq]
        exact good
      obtain ⟨hu, ha⟩ := (extend_iff shift w u a).mp hgood
      exact mem_biUnion.mpr ⟨u, (ih.2 u).mpr ⟨Nat.mod_lt _ pos, hu⟩,
        mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr small, ha⟩, eq⟩⟩

/-- The canonical survivors themselves satisfy the tree recurrence. -/
theorem tree_exists : ∃ T : ℕ → Finset ℕ, T 0 = {0} ∧ (∀ w : ℕ, T (w+1) = (T w).biUnion (fun u => ((range 3).filter fun a =>
      (4 ^ u / 3 ^ (w + 1) + a) % 3 ≠ 2).image (fun a => u + 3 ^ w * a))) := by
  let T : ℕ → Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) {0} (fun w S => S.biUnion (fun u => ((range 3).filter fun a =>
      (4 ^ u / 3 ^ (w + 1) + a) % 3 ≠ 2).image (fun a => u + 3 ^ w * a)))
  exact ⟨T, rfl, fun _ => rfl⟩

theorem exact_count (shift : H1) (w : ℕ) :
    ((range (3 ^ w)).filter fun j => 2 ∉ Nat.digits 3 (4 ^ j % 3 ^ (w + 1))).card =
      2 ^ w := by
  obtain ⟨T, h0, step⟩ := tree_exists
  obtain ⟨hc, spec⟩ := tree_spec shift T h0 step w
  have he : ((range (3 ^ w)).filter fun j => 2 ∉ Nat.digits 3 (4 ^ j % 3 ^ (w + 1))) =
      T w := by
    ext j
    rw [mem_filter, mem_range, spec]
  rwa [he]

/-- The enlarged low block ends no later than the start of the high block. -/
theorem positions {j : ℕ} (big : 3 ^ 8 ≤ j) :
    let w := Nat.log 3 j + 1
    let d := Nat.log 9 j + 4
    d + 1 ≤ w + 1 ∧ w + 1 ≤ Nat.log 3 (4 ^ j) - d := by
  intro w d
  have log8 := Nat.le_log_of_pow_le (by decide : 1 < 3) big
  have dform : d = Nat.log 3 j / 2 + 4 := by
    unfold d
    rw [← Nat.log_pow_left 3 2 j]
  have depth : ∀ n : ℕ, 8 ≤ n → 2*n+3 ≤ 3 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ]; omega
  have enough := (depth _ log8).trans (Nat.pow_log_le_self 3 (by omega : j ≠ 0))
  have high := Nat.le_log_of_pow_le (by decide : 1 < 3)
    (show 3 ^ j ≤ 4 ^ j from Nat.pow_le_pow_left (by decide) _)
  unfold w
  omega

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_2_R2.H2 := by
  intro shift remaining
  unfold OMA.R_OeisA259667_conjecture_2_R2.H2
  intro j big d low cut high
  let w := Nat.log 3 j + 1
  obtain ⟨T, zero, step⟩ := tree_exists
  obtain ⟨hd, hw⟩ := positions big
  have dw : d + 1 ≤ cut := hd.trans hw
  have bound : j < 3 ^ w := Nat.lt_pow_succ_log_self (by decide) j
  by_contra miss
  have all : 2 ∉ Nat.digits 3 (4 ^ j % 3 ^ cut) := by
    rw [split_iff (d+1), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 dw),
      ← residue shift d j]
    exact ⟨low, miss⟩
  have pair := (split_iff (w+1) _).mp all
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hw)] at pair
  have mem := ((tree_spec shift T zero step w).2 j).mpr ⟨bound, pair.1⟩
  exact pair.2 (remaining T zero step w j mem big rfl low high)

/-- The sparse condition is also necessary. Both original endpoint
hypotheses are retained verbatim. -/
theorem converse (shift : H1) (original : OMA.R_OeisA259667_conjecture_2_R2.H2) : H2 := by
  unfold H2
  intro T zero step w j mem big heq d low cut high
  have hw : w + 1 ≤ cut := by rw [← heq]; exact (positions big).2
  have live := (((tree_spec shift T zero step w).2 j).mp mem).2
  by_contra miss
  have all : 2 ∉ Nat.digits 3 (4 ^ j % 3 ^ cut) := by
    rw [split_iff (w+1), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hw)]
    exact ⟨live, miss⟩
  exact ((split_iff (d+1) _).mp all).2 (original j big low high)

end OMA.R_OeisA259667_conjecture_2_R2_H2_R2
