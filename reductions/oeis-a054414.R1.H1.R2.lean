import OMAReductions.R_oeis_a054414_R1

-- Credit: @ihor-sokoliuk
/-!
# Lifting the surviving even classes of A054414

The list and six-digit starting condition are from the parent reduction
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a054414.R1.lean
We extend the period at each step and test the ordinary unpadded digits
of the high quotient on consecutive bands of exponents.
-/

namespace OMA.R_oeis_a054414_R1_H1_R2

open Finset
open scoped Classical

/-- Each active starting class has exactly 2^r descendants in every
complete interval of exponents, including intervals not starting at zero. -/
def H1 : Prop :=
  ∀ A : List ℕ,
    let W := fun r k : ℕ => k % 486 ∈ A ∧ ∀ i < r+6, 2^k / 3^i % 3 ≠ 0
    ∀ r b : ℕ, ((Ico b (b + 486*3^r)).filter (W r)).card =
      ((range 486).filter (W 0)).card * 2^r

/-- The remaining high-quotient test. Every band has two complete
periods. Entries below the given cutoff count automatically. -/
def H2 : Prop :=
  let A : List ℕ := [22, 32, 40, 50, 64, 76, 82, 86, 98, 104, 148, 152, 184, 190, 194, 212, 242, 244, 248, 266, 280, 296, 352, 364, 388, 400, 404, 422, 442, 458, 472, 476]
  ∀ r : ℕ,
    let M := 486*3^r
    64*2^r ≤ ((Ico M (3*M)).filter fun k =>
      (k % 486 ∈ A ∧ ∀ i < r+6, 2^k / 3^i % 3 ≠ 0) ∧
      (k < 1024 ∨ 0 ∈ Nat.digits 3 (2^k / 3^(r+6)))).card

/-- Exact binomial lifting. The coefficient of the first nonconstant
power of three is always one modulo three. -/
theorem binomial_lift (t : ℕ) :
    ∃ u : ℕ, 2^(2*3^t) = 1 + 3^(t+1)*(1+3*u) := by
  induction t with
  | zero => exact ⟨0, by decide⟩
  | succ t ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u + 3^t*(1+3*u)^2 + (3^t)^2*(1+3*u)^3, ?_⟩
    rw [pow_succ 3 t, ← mul_assoc, pow_mul 2, hu, pow_succ 3 (t+1), pow_succ 3 t]
    ring

/-- One period preserves the low digits and advances the next digit by
the nonzero residue of 2^k modulo three. -/
theorem shift (r k : ℕ) :
    let M := 486*3^r
    let D := 3^(r+6)
    2^(k+M) % D = 2^k % D ∧
    2^(k+M) / D % 3 = (2^k / D + 2^k) % 3 := by
  intro M D
  obtain ⟨u, hu⟩ := binomial_lift (r+5)
  have per : 2^M = 1 + D*(1+3*u) := by
    have eq : M = 2 * 3^(r+5) := by unfold M; rw [pow_add]; ring
    rw [eq]
    exact hu
  have lift : 2^(k+M) = 2^k + D * (2^k + 3*(2^k*u)) := by
    rw [pow_add, per]
    ring
  have hd : 0 < D := by unfold D; positivity
  rw [lift, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hd, ← add_assoc,
    Nat.add_mul_mod_self_left]
  exact ⟨rfl, rfl⟩

/-- Agreement modulo a power of three fixes all the positions below it. -/
theorem bits {d x y : ℕ} (he : x % 3^d = y % 3^d) (i : ℕ) (hi : i < d) :
    x / 3^i % 3 = y / 3^i % 3 := by
  have dv : 3^i * 3 ∣ (3:ℕ)^d := by rw [← pow_succ]; exact pow_dvd_pow 3 hi
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y,
    ← Nat.mod_mod_of_dvd x dv, ← Nat.mod_mod_of_dvd y dv, he]

theorem periodic (A : List ℕ) (r : ℕ) :
    Function.Periodic (fun k : ℕ => k % 486 ∈ A ∧ ∀ i < r+6, 2^k / 3^i % 3 ≠ 0)
      (486*3^r) := by
  intro k
  apply propext
  dsimp only
  rw [Nat.add_mul_mod_self_left]
  exact and_congr_right fun _ => forall_congr' fun i =>
    forall_congr' fun hi => by rw [bits (shift r k).1 i hi]

/-- Exactly two of the three children of a live suffix survive. The
indicator form is useful when summing over the parent residues. -/
theorem children (A : List ℕ) (r k : ℕ) :
    let W := fun s t : ℕ => t % 486 ∈ A ∧ ∀ i < s+6, 2^t / 3^i % 3 ≠ 0
    let M := 486*3^r
    let F := fun s t => if W s t then 1 else (0 : ℕ)
    F (r+1) k + F (r+1) (k+M) + F (r+1) (k+M+M) = 2*F r k := by
  intro W M F
  let D := 3^(r+6)
  have step (t : ℕ) : W (r+1) t ↔ W r t ∧ 2^t / D % 3 ≠ 0 := by
    constructor
    · exact fun h => ⟨⟨h.1, fun i hi => h.2 i (by omega)⟩, h.2 (r+6) (by omega)⟩
    · rintro ⟨⟨ht, hlo⟩, hhi⟩
      refine ⟨ht, fun i hi => ?_⟩
      rcases lt_or_eq_of_le (show i ≤ r+6 by omega) with lt | rfl
      · exact hlo i lt
      exact hhi
  have old (t : ℕ) : W r (t+M) = W r t := periodic A r t
  have new (t : ℕ) : 2^(t+M) / D % 3 = (2^t / D + 2^t) % 3 := (shift r t).2
  have same : 2^(k+M) % 3 = 2^k % 3 := by
    have dv : 3 ∣ D := dvd_pow_self _ (by omega : r+6 ≠ 0)
    rw [← Nat.mod_mod_of_dvd _ dv, ← Nat.mod_mod_of_dvd (2^k) dv, (shift r k).1]
  have nz : 2^k % 3 ≠ 0 := by
    intro eq
    exact (by decide : ¬ 3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow
      (Nat.dvd_of_mod_eq_zero eq))
  have twice : 2^(k+M+M) / D % 3 = (2^k / D + 2^k + 2^k) % 3 := by
    rw [new, Nat.add_mod, new, same, ← Nat.add_mod]
  unfold F
  simp only [step, old, twice, new]
  by_cases live : W r k
  · simp only [live, true_and, if_true]
    rw [Nat.add_mod (2^k/D + 2^k) (2^k) 3, Nat.add_mod (2^k/D) (2^k) 3]
    have h0 := Nat.mod_lt (2^k/D) (by decide : 0 < 3)
    have h1 := Nat.mod_lt (2^k) (by decide : 0 < 3)
    interval_cases a : 2^k%3 <;> interval_cases b : 2^k/D%3 <;> first | omega | decide
  simp [live]

/- All 32 listed residues really do avoid zero in the low six places.
The finite check is over one starting period only. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem starting :
    let A : List ℕ := [22, 32, 40, 50, 64, 76, 82, 86, 98, 104, 148, 152, 184, 190, 194, 212, 242, 244, 248, 266, 280, 296, 352, 364, 388, 400, 404, 422, 442, 458, 472, 476]
    ((range 486).filter fun k => k%486 ∈ A ∧
      ∀ i < (6:ℕ), 2^k / 3^i % 3 ≠ 0).card = 32 := by
  decide +kernel

/-- The bands of two periods cover all exponents in the parent. -/
theorem band (k : ℕ) (hk : 1024 ≤ k) :
    ∃ r : ℕ, 486*3^r ≤ k ∧ k < 3*(486*3^r) := by
  obtain ⟨r, lo, hi⟩ := exists_nat_pow_near (by omega : 1 ≤ k / 486) (by decide : 1 < 3)
  rw [pow_succ] at hi
  exact ⟨r, by omega, by omega⟩

/-- No leading zeros are used. The retained quotient is positive. -/
theorem enough_digits (r k : ℕ) (hk : 486*3^r ≤ k) : 3^(r+6) ≤ (2:ℕ)^k := by
  have h := Nat.lt_pow_self (n := r) (by decide : 1 < 3)
  calc
    (3:ℕ)^(r+6) ≤ (2^2)^(r+6) := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*(r+6)) := (pow_mul 2 2 _).symm
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)

/-- Removing nonzero low places preserves the occurrence of zero in the
standard, variable-length list of ternary digits. -/
theorem strip (d x : ℕ) (hx : 3^d ≤ x)
    (low : ∀ i < d, x / 3^i % 3 ≠ 0) :
    0 ∈ Nat.digits 3 x ↔ 0 ∈ Nat.digits 3 (x / 3^d) := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    have pos : 0 < x := lt_of_lt_of_le (by positivity) hx
    have last : x % 3 ≠ 0 := by simpa using low 0 (by omega)
    have bound : 3^d ≤ x / 3 := by
      rw [Nat.le_div_iff_mul_le (by decide), ← pow_succ]
      exact hx
    have rest : ∀ i < d, (x / 3) / 3^i % 3 ≠ 0 := by
      intro i hi
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact low (i+1) (by omega)
    rw [Nat.digits_def' (by decide : 1 < 3) pos, List.mem_cons, or_iff_right last.symm,
      ih _ bound rest, Nat.div_div_eq_div_mul, ← pow_succ']

/-- Each exponent band consists of two adjacent complete periods. -/
theorem twice_count (counts : H1) (A : List ℕ) (r : ℕ) :
    let W := fun s k : ℕ => k % 486 ∈ A ∧ ∀ i < s+6, 2^k / 3^i % 3 ≠ 0
    let M := 486*3^r
    ((Ico M (3*M)).filter (W r)).card =
      2 * (((range 486).filter (W 0)).card * 2^r) := by
  intro W M
  rw [show 3*M = (M+M)+M by omega, ← Ico_union_Ico_eq_Ico
      (Nat.le_add_right M M) (Nat.le_add_right (M+M) M),
      filter_union, card_union_of_disjoint]
  · rw [two_mul]
    exact congrArg₂ Nat.add (counts A r M) (counts A r (M+M))
  exact (Ico_disjoint_Ico_consecutive _ _ _).mono (filter_subset _ _) (filter_subset _ _)

theorem high_iff (counts : H1) : H2 ↔ OMA.R_oeis_a054414_R1.H1 := by
  let A : List ℕ := [22, 32, 40, 50, 64, 76, 82, 86, 98, 104, 148, 152, 184, 190, 194, 212, 242, 244, 248, 266, 280, 296, 352, 364, 388, 400, 404, 422, 442, 458, 472, 476]
  let W := fun r k : ℕ => k % 486 ∈ A ∧ ∀ i < r+6, 2^k / 3^i % 3 ≠ 0
  let M := fun r : ℕ => 486*3^r
  let S := fun r => (Ico (M r) (3*M r)).filter (W r)
  let E := fun r => (Ico (M r) (3*M r)).filter fun k =>
    W r k ∧ (k < 1024 ∨ 0 ∈ Nat.digits 3 (2^k / 3^(r+6)))
  have full (r : ℕ) : (S r).card = 64*2^r := by
    have init : ((range 486).filter (W 0)).card = 32 := starting
    have eq : (S r).card = 2 * (((range 486).filter (W 0)).card * 2^r) :=
      twice_count counts A r
    rw [eq, init, ← mul_assoc, show (2:ℕ) * 32 = 64 by decide]
  change (∀ r, 64*2^r ≤ (E r).card) ↔ _
  constructor
  · intro passes k hk cls
    obtain ⟨r, lo, hi⟩ := band k hk
    by_cases low : ∀ i < r+6, 2^k / 3^i % 3 ≠ 0
    · have sub : E r ⊆ S r := by
        intro t ht
        obtain ⟨hb, hw, _⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨hb, hw⟩
      have eq := eq_of_subset_of_card_le sub ((full r).le.trans (passes r))
      have good : k ∈ E r := by
        rw [eq]
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨lo, hi⟩, cls, low⟩
      exact (strip _ _ (enough_digits r k lo) low).mpr
        ((mem_filter.mp good).2.2.resolve_left hk.not_gt)
    push Not at low
    obtain ⟨i, hi, hit⟩ := low
    exact OMA.R_oeis_a054414_R1.digit_mem i _
      ((Nat.pow_le_pow_right (by decide) hi).trans (enough_digits r k lo)) hit
  · intro parent r
    rw [← full]
    apply card_le_card
    intro k hk
    obtain ⟨hb, hw⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hb, hw, or_iff_not_imp_left.mpr ?_⟩
    intro h
    have lo := (mem_Ico.mp hb).1
    exact (strip _ _ (enough_digits r k lo) hw.2).mp
      (parent k (by omega) hw.1)

theorem main : H1 → H2 → OMA.R_oeis_a054414_R1.H1 := by
  intro counts
  exact (high_iff counts).mp

end OMA.R_oeis_a054414_R1_H1_R2
