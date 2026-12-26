import OMAReductions.R_oeis_a237615_R1

-- Credit: @ihor-sokoliuk
/-!
# A237615, greedy interval covers for the unshifted count

This uses the original count and prime-index convention from
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a237615.lean
and addresses the first branch of
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a237615.R1.lean

At a covered endpoint e, try all valid intervals containing e+1.
The one-based prime index i satisfies i < k(e+1), since the i-th prime
is at least i+1. If nothing extends the cover, the endpoint stays put.
-/

namespace OMA.R_oeis_a237615_R1_H1_R1

open Finset OMA.S_oeis_a237615

/-- Greedy optimality against all finite covers of an integer interval.
The extremal one-step condition is stated without requiring the
interval family to be finite. -/
def H1 : Prop :=
  ∀ (α : Type) (C : α → ℕ → Prop) (f : ℕ → ℕ),
    (∀ i x y z, x ≤ y → y ≤ z → C i x → C i z → C i y) →
    (∀ e, e ≤ f e) →
    (∀ e y, e < y → (y ≤ f e ↔ ∃ i, C i (e+1) ∧ C i y)) →
    ∀ j e y : ℕ, y ≤ f^[j] e ↔
      ∃ S : Finset α, S.card ≤ j ∧ ∀ n, e < n → n ≤ y → ∃ i ∈ S, C i n

/-- Unbounded growth of a precisely specified finite search, starting
just before the first integer to be covered. -/
def H2 : Prop :=
  let step := fun e : ℕ => max e <|
    (range (e+1)).sup fun k => (range (k*(e+1))).sup fun i =>
      if 0 < k ∧ (k^2+k-1).Prime ∧ i.Prime ∧
          Nat.nth Nat.Prime (i-1) ≤ k*(e+1) ∧ k*(e+1) < Nat.nth Nat.Prime i
      then (Nat.nth Nat.Prime i - 1) / k else 0
  ∀ y : ℕ, ∃ j : ℕ, y ≤ step^[j] 5

/-- Here i is the one-based index, while Nat.nth starts at zero.
The prime at the lower endpoint is included. -/
theorem thresholds (x i : ℕ) (hi : 0 < i) :
    Nat.primeCounting x = i ↔
    Nat.nth Nat.Prime (i-1) ≤ x ∧ x < Nat.nth Nat.Prime i := by
  change Nat.count Nat.Prime (x+1) = i ↔ _
  have lo := Nat.lt_nth_iff_count_lt (p := Nat.Prime) Nat.infinite_setOfPred_prime (a := i-1) (b := x+1)
  have up := Nat.count_le_iff_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime (a := x+1) (b := i)
  omega

/-- Witnesses, interval convexity, and the finite greedy step. -/
theorem intervals :
    let C := fun t : ℕ × ℕ => fun x : ℕ =>
      0 < t.1 ∧ t.1 < x ∧ (t.1^2+t.1-1).Prime ∧ t.2.Prime ∧
        Nat.nth Nat.Prime (t.2-1) ≤ t.1*x ∧ t.1*x < Nat.nth Nat.Prime t.2
    let step := fun e : ℕ => max e <|
      (range (e+1)).sup fun k => (range (k*(e+1))).sup fun i =>
        if 0 < k ∧ (k^2+k-1).Prime ∧ i.Prime ∧
            Nat.nth Nat.Prime (i-1) ≤ k*(e+1) ∧ k*(e+1) < Nat.nth Nat.Prime i
        then (Nat.nth Nat.Prime i - 1) / k else 0
    (∀ x, 0 < a x ↔ ∃ t, C t x) ∧
    (∀ t x y z, x ≤ y → y ≤ z → C t x → C t z → C t y) ∧
    (∀ e, e ≤ step e) ∧
    (∀ e y, e < y → (y ≤ step e ↔ ∃ t, C t (e+1) ∧ C t y)) := by
  intro C step
  refine ⟨?_, ?_, fun _ => le_max_left _ _, ?_⟩
  · intro x
    rw [a, card_pos]
    constructor
    · rintro ⟨k,hk⟩
      obtain ⟨hk,hpoly,hπ⟩ := mem_filter.mp hk
      obtain ⟨hk₀,hkx⟩ := mem_Ioo.mp hk
      exact ⟨(k,Nat.primeCounting (k*x)),hk₀,hkx,hpoly,hπ,
        (thresholds _ _ hπ.pos).mp rfl⟩
    · rintro ⟨⟨k,i⟩,hk,hkx,hpoly,hi,hl,hu⟩
      refine ⟨k,mem_filter.mpr ⟨mem_Ioo.mpr ⟨hk,hkx⟩,hpoly,?_⟩⟩
      rwa [(thresholds (k*x) i hi.pos).mpr ⟨hl,hu⟩]
  · rintro ⟨k,i⟩ x y z hxy hyz ⟨hk,hkx,hp,hi,hl,_⟩ ⟨_,_,_,_,_,hu⟩
    exact ⟨hk,hkx.trans_le hxy,hp,hi,hl.trans (Nat.mul_le_mul_left k hxy),
      lt_of_le_of_lt (Nat.mul_le_mul_left k hyz) hu⟩
  intro e y hy
  have pos : (⊥ : ℕ) < y := Nat.zero_le e |>.trans_lt hy
  unfold step
  rw [le_max_iff, or_iff_right (not_le.mpr hy), Finset.le_sup_iff pos]
  simp only [Finset.le_sup_iff pos, mem_range]
  constructor
  · rintro ⟨k,hke,i,_,h⟩
    split at h
    · rename_i ok
      obtain ⟨hk,hp,hi,hl,hu⟩ := ok
      have upper := (Nat.le_div_iff_mul_le hk).mp h
      rw [mul_comm y k] at upper
      have hh := Nat.add_two_le_nth_prime i
      have hl' : Nat.nth Nat.Prime (i-1) ≤ k*y := hl.trans (Nat.mul_le_mul_left k hy)
      have hu' : k*y < Nat.nth Nat.Prime i := by omega
      exact ⟨(k,i),⟨hk,hke,hp,hi,hl,hu⟩,hk,hke.trans_le hy,hp,hi,hl',hu'⟩
    · exact (hy.not_ge (h.trans (Nat.zero_le _))).elim
  · rintro ⟨⟨k,i⟩,h,h'⟩
    change 0 < k ∧ k < e+1 ∧ (k^2+k-1).Prime ∧ i.Prime ∧
      Nat.nth Nat.Prime (i-1) ≤ k*(e+1) ∧ k*(e+1) < Nat.nth Nat.Prime i at h
    obtain ⟨hk,hke,hp,hi,hl,hu⟩ := h
    have bound : i < k*(e+1) := by
      have := Nat.add_two_le_nth_prime (i-1)
      omega
    refine ⟨k,hke,i,bound,?_⟩
    rw [if_pos ⟨hk,hp,hi,hl,hu⟩, Nat.le_div_iff_mul_le hk, mul_comm y k]
    have h'up : k*y < Nat.nth Nat.Prime i := h'.2.2.2.2.2
    omega

/-- At each budget j the computed endpoint is the largest prefix
that can be covered with at most j prime-index intervals. -/
theorem optimal (greedy : H1) :
    let C := fun t : ℕ × ℕ => fun x : ℕ =>
      0 < t.1 ∧ t.1 < x ∧ (t.1^2+t.1-1).Prime ∧ t.2.Prime ∧
        Nat.nth Nat.Prime (t.2-1) ≤ t.1*x ∧ t.1*x < Nat.nth Nat.Prime t.2
    let step := fun e : ℕ => max e <|
      (range (e+1)).sup fun k => (range (k*(e+1))).sup fun i =>
        if 0 < k ∧ (k^2+k-1).Prime ∧ i.Prime ∧
            Nat.nth Nat.Prime (i-1) ≤ k*(e+1) ∧ k*(e+1) < Nat.nth Nat.Prime i
        then (Nat.nth Nat.Prime i - 1) / k else 0
    ∀ j y : ℕ, y ≤ step^[j] 5 ↔
      ∃ S : Finset (ℕ × ℕ), S.card ≤ j ∧ ∀ n, 5 < n → n ≤ y → ∃ t ∈ S, C t n := by
  intro C step j y
  obtain ⟨_,convex,inc,spec⟩ := intervals
  exact greedy _ C step convex inc spec j 5 y

/-- An orbit which never stalls crosses every natural cutoff. -/
theorem reaches (f : ℕ → ℕ) (h : ∀ j : ℕ, f^[j] 5 < f (f^[j] 5)) :
    ∀ y : ℕ, ∃ j : ℕ, y ≤ f^[j] 5 := by
  have lower (j : ℕ) : 5+j ≤ f^[j] 5 := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (Nat.succ_le_succ ih) (h j)
  exact fun y => ⟨y, le_trans (by omega : y ≤ 5+y) (lower y)⟩

theorem orbit_lower (f : ℕ → ℕ) (inc : ∀ e, e ≤ f e) (j : ℕ) : 5 ≤ f^[j] 5 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (inc _)

theorem criterion (greedy : H1) : OMA.R_oeis_a237615_R1.H1 ↔ H2 := by
  let step := fun e : ℕ => max e <|
    (range (e+1)).sup fun k => (range (k*(e+1))).sup fun i =>
      if 0 < k ∧ (k^2+k-1).Prime ∧ i.Prime ∧
          Nat.nth Nat.Prime (i-1) ≤ k*(e+1) ∧ k*(e+1) < Nat.nth Nat.Prime i
      then (Nat.nth Nat.Prime i - 1) / k else 0
  change (∀ n, 5 < n → 0 < a n) ↔ ∀ y : ℕ, ∃ j : ℕ, y ≤ step^[j] 5
  obtain ⟨witness,_,inc,spec⟩ := intervals
  constructor
  · intro positive
    apply reaches step
    intro j
    obtain ⟨t,ht⟩ := (witness _).mp (positive _ (Nat.lt_succ_of_le (orbit_lower step inc j)))
    exact (spec _ _ (Nat.lt_succ_self _)).mpr ⟨t,ht,ht⟩
  · intro reach n hn
    obtain ⟨j,hj⟩ := reach n
    obtain ⟨S,_,cover⟩ := (optimal greedy j n).mp hj
    obtain ⟨t,_,ht⟩ := cover n hn le_rfl
    exact (witness n).mpr ⟨t,ht⟩

/-- Failure is detected by a finite stall. The next integer then gives
the least counterexample above five. -/
theorem first_gap (greedy : H1) :
    let step := fun e : ℕ => max e <|
      (range (e+1)).sup fun k => (range (k*(e+1))).sup fun i =>
        if 0 < k ∧ (k^2+k-1).Prime ∧ i.Prime ∧
            Nat.nth Nat.Prime (i-1) ≤ k*(e+1) ∧ k*(e+1) < Nat.nth Nat.Prime i
        then (Nat.nth Nat.Prime i - 1) / k else 0
    ¬ OMA.R_oeis_a237615_R1.H1 ↔
    ∃ j : ℕ,
      let e := step^[j] 5
      step e = e ∧ a (e+1) = 0 ∧ ∀ n, 5 < n → n ≤ e → 0 < a n := by
  intro step
  obtain ⟨witness,_,inc,spec⟩ := intervals
  constructor
  · intro fail
    have stall : ∃ j : ℕ, step (step^[j] 5) = step^[j] 5 := by
      by_contra! never
      exact fail ((criterion greedy).mpr
        (reaches step (fun j => lt_of_le_of_ne (inc _) (Ne.symm (never j)))))
    obtain ⟨j,hj⟩ := stall
    refine ⟨j,hj,?_,?_⟩
    · apply Nat.eq_zero_of_not_pos
      intro h
      obtain ⟨t,ht⟩ := (witness _).mp h
      have bad : step^[j] 5 + 1 ≤ step (step^[j] 5) :=
        (spec _ _ (Nat.lt_succ_self _)).mpr ⟨t,ht,ht⟩
      exact (Nat.lt_succ_self _).not_ge (bad.trans_eq hj)
    · intro n hn hu
      obtain ⟨S,_,cover⟩ := (optimal greedy j n).mp hu
      obtain ⟨t,_,ht⟩ := cover n hn le_rfl
      exact (witness n).mpr ⟨t,ht⟩
  · rintro ⟨j,_,hz,_⟩ positive
    exact (positive _ (Nat.lt_succ_of_le (orbit_lower step inc j))).ne' hz

theorem main : H1 → H2 → OMA.R_oeis_a237615_R1.H1 :=
  fun greedy => (criterion greedy).mpr

end OMA.R_oeis_a237615_R1_H1_R1
