import OMAReductions.R_mo_282159_R1

-- Credit: @ihor-sokoliuk

/-! # Finite modular tests for the odd-divisor floor walk

The exact-division case d = 1 of the next-index product congruence was
suggested by @kkvirani in the earlier team note. Here the correction term
is retained for arbitrary offsets and arbitrary floor divisions.
-/

open Finset

namespace OMA.R_mo_282159_R1_H1_R1

/-- Reduction modulo a divisor of the next index, with the actual remainder. -/
def H1 : Prop :=
  ∀ n d A q : ℕ, 0 < n → q ∣ n + 1 →
    let P := A * (A + d)
    let C := A + P / n
    let T : ℤ := ((P % n : ℕ) : ℤ) + A - P
    ((C : ℤ) ≡ T [ZMOD (q : ℤ)]) ∧
      (q ∣ C * (C + d) ↔ (q : ℤ) ∣ T * (T + d))

/-- Every finite horizon admits a pair in the same bounded box. The state
at index k+1 is stored modulo the product of k+1 through H+1. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ H : ℕ, ∃ d ∈ Icc 0 B, ∃ s ∈ Icc 1 B,
    let M := fun k : ℕ => ∏ j ∈ Icc (k + 1) (H + 1), j
    let V := fun k : ℕ => Nat.rec (motive := fun _ => ℕ) (s % M 0)
        (fun i a => (a + a * (a + d) / (i + 1)) % M (i + 1)) k
    ∀ k ∈ range H,
        let P := V k * (V k + d)
        let T : ℤ := ((P % (k + 1) : ℕ) : ℤ) + Int.ofNat (V k) - Int.ofNat P
        ((ordCompl[2] (k + 2) : ℕ) : ℤ) ∣ T * (T + d)

/-- The product of the remaining indices releases one factor per division. -/
lemma shrink {H k : ℕ} (hk : k < H) :
    (∏ j ∈ Icc (k + 1) (H + 1), j) =
      (k + 1) * ∏ j ∈ Icc (k + 1 + 1) (H + 1), j := by
  have hi : Icc (k + 1) (H + 1) = insert (k + 1) (Icc (k + 1 + 1) (H + 1)) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  rw [hi, prod_insert (by simp)]

lemma floor_mod {a b n m : ℕ} (hn : 0 < n) (h : a ≡ b [MOD n * m]) :
    a / n ≡ b / n [MOD m] := by
  have hr : a % n = b % n := h.of_dvd (dvd_mul_right n m)
  apply Nat.ModEq.mul_left_cancel' hn.ne'
  apply Nat.ModEq.add_left_cancel' (a % n)
  conv_rhs => rw [hr, Nat.mod_add_div]
  rw [Nat.mod_add_div]
  exact h

lemma advance_mod {a b n m : ℕ} (d : ℕ) (hn : 0 < n) (h : a ≡ b [MOD n * m]) :
    a + a * (a + d) / n ≡ b + b * (b + d) / n [MOD m] := by
  exact (h.of_dvd (dvd_mul_left _ _)).add (floor_mod hn (h.mul (h.add_right d)))

/-- Prefix agreement holds without assuming that any division is exact. -/
lemma track (H d s : ℕ) :
    let M := fun k : ℕ => ∏ j ∈ Icc (k + 1) (H + 1), j
    let V := fun k : ℕ => Nat.rec (motive := fun _ => ℕ) (s % M 0)
        (fun i a => (a + a * (a + d) / (i + 1)) % M (i + 1)) k
    let W := fun k : ℕ => Nat.rec (motive := fun _ => ℕ) s
        (fun i a => a + a * (a + d) / (i + 1)) k
    ∀ k ≤ H, V k ≡ W k [MOD M k] := by
  intro M V W k hk
  induction k with
  | zero => exact Nat.mod_modEq s (M 0)
  | succ k ih =>
    have h := ih (by omega)
    have eq : M k = (k + 1) * M (k + 1) := shrink (by omega)
    rw [eq] at h
    change (V k + V k * (V k + d) / (k + 1)) % M (k + 1) ≡
      W k + W k * (W k + d) / (k + 1) [MOD M (k + 1)]
    exact (Nat.mod_modEq _ _).trans (advance_mod d (by omega) h)

/-- Only the odd part of each index needs to be tested. -/
lemma odd_part {n : ℕ} (hn : 0 < n) (a : ℕ) :
    ordCompl[2] n ∣ a ↔ ∀ q : ℕ, Odd q → q ∣ n → q ∣ a := by
  constructor
  · intro h q ho hd
    exact (Nat.dvd_ordCompl_of_dvd_not_dvd hd ho.not_two_dvd_nat).trans h
  · intro h
    exact h _ (Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hn.ne'))
      (Nat.ordCompl_dvd n 2)

/-- The bounded-state polynomial check at k tests the full walk at index k+2. -/
lemma check_iff (step : H1) (H d s k : ℕ) (hk : k < H) :
    let M := fun k : ℕ => ∏ j ∈ Icc (k + 1) (H + 1), j
    let V := fun k : ℕ => Nat.rec (motive := fun _ => ℕ) (s % M 0)
        (fun i a => (a + a * (a + d) / (i + 1)) % M (i + 1)) k
    let W := fun k : ℕ => Nat.rec (motive := fun _ => ℕ) s
        (fun i a => a + a * (a + d) / (i + 1)) k
    (let P := V k * (V k + d)
        let T : ℤ := ((P % (k + 1) : ℕ) : ℤ) + Int.ofNat (V k) - Int.ofNat P
        ((ordCompl[2] (k + 2) : ℕ) : ℤ) ∣ T * (T + d)) ↔
      ∀ q : ℕ, Odd q → q ∣ k + 2 → q ∣ W (k + 1) * (W (k + 1) + d) := by
  intro M V W
  let q := ordCompl[2] (k + 2)
  have hq : q ∣ k + 2 := Nat.ordCompl_dvd _ _
  have hl : q ∣ M (k + 1) := hq.trans (dvd_prod_of_mem (fun j => j)
    (show k + 2 ∈ Icc (k + 1 + 1) (H + 1) from mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have h : V k ≡ W k [MOD (k + 1) * M (k + 1)] := by
    have hM : M k = (k + 1) * M (k + 1) := shrink hk
    rw [← hM]
    exact track H d s k hk.le
  have hc := advance_mod d (by omega) h
  have hp := (hc.mul (hc.add_right d)).dvd_iff hl
  exact ((step (k + 1) d (V k) q (by omega) hq).2.symm.trans hp).trans
    (odd_part (show 0 < k + 2 by omega) _)

lemma state_bound (H d s : ℕ) :
    let M := fun k : ℕ => ∏ j ∈ Icc (k + 1) (H + 1), j
    let V := fun k : ℕ => Nat.rec (motive := fun _ => ℕ) (s % M 0)
        (fun i a => (a + a * (a + d) / (i + 1)) % M (i + 1)) k
    ∀ k : ℕ, V k < M k := by
  intro M V k
  have pos : 0 < M k := by
    apply Finset.prod_pos
    intro j hj
    exact lt_of_lt_of_le (by omega : 0 < k + 1) (mem_Icc.mp hj).1
  cases k with
  | zero => exact Nat.mod_lt _ pos
  | succ k => exact Nat.mod_lt _ pos

/-- A finite choice box has a permanent witness if it has a witness for each
initial segment. The failing horizon for a bad box is at most one plus the
maximum of a choice of one bad index for each candidate. -/
lemma persistent (S : Finset (ℕ × ℕ)) (P : (ℕ × ℕ) → ℕ → Prop)
    (h : ∀ H : ℕ, ∃ u ∈ S, ∀ k < H, P u k) : ∃ u ∈ S, ∀ k, P u k := by
  classical
  by_contra! bad
  have fail : ∀ u : ℕ × ℕ, ∃ k : ℕ, u ∈ S → ¬ P u k := by
    intro u
    by_cases hu : u ∈ S
    · obtain ⟨k, hk⟩ := bad u hu
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun hm => (hu hm).elim⟩
  choose F hF using fail
  obtain ⟨u, hu, good⟩ := h (S.sup F + 1)
  exact hF u hu (good (F u) (Nat.lt_succ_of_le (Finset.le_sup hu)))

/-- Positive-index walks are determined by their offset and first value. -/
lemma deterministic (d : ℕ) (w : ℕ → ℕ)
    (hw : ∀ i : ℕ, 0 < i → w (i + 1) = w i + w i * (w i + d) / i) :
    let s := w 1
    let W := fun k : ℕ => Nat.rec (motive := fun _ => ℕ) s
        (fun i a => a + a * (a + d) / (i + 1)) k
    ∀ k : ℕ, W k = w (k + 1) := by
  intro s W k
  induction k with
  | zero => rfl
  | succ k ih =>
    change W k + W k * (W k + d) / (k + 1) = w (k + 1 + 1)
    rw [ih, hw (k + 1) (by omega)]

lemma necessary (step : H1) (sol : OMA.R_mo_282159_R1.H1) : H2 := by
  obtain ⟨d, w, hs, hw, hd⟩ := sol
  refine ⟨max d (w 1), ?_⟩
  intro H
  refine ⟨d, mem_Icc.mpr ⟨Nat.zero_le d, le_max_left _ _⟩,
    w 1, mem_Icc.mpr ⟨hs, le_max_right _ _⟩, ?_⟩
  intro M V k hk
  apply (check_iff step H d (w 1) k (mem_range.mp hk)).mpr
  intro q ho hq
  have he := deterministic d w hw (k + 1)
  rw [he]
  exact hd (k + 2) q (by omega) ho hq

theorem main : H1 → H2 → OMA.R_mo_282159_R1.H1 := by
  intro step finite
  obtain ⟨B, box⟩ := finite
  let S := (Icc 0 B) ×ˢ (Icc 1 B)
  let W := fun (d s : ℕ) => fun k : ℕ => Nat.rec (motive := fun _ => ℕ) s
        (fun i a => a + a * (a + d) / (i + 1)) k
  let P := fun (u : ℕ × ℕ) (k : ℕ) =>
    ∀ q : ℕ, Odd q → q ∣ k + 2 →
      q ∣ W u.1 u.2 (k + 1) * (W u.1 u.2 (k + 1) + u.1)
  have goodPrefixes : ∀ H : ℕ, ∃ u ∈ S, ∀ k < H, P u k := by
    intro H
    obtain ⟨d, hd, s, hs, tests⟩ := box H
    refine ⟨(d, s), mem_product.mpr ⟨hd, hs⟩, ?_⟩
    intro k hk
    exact (check_iff step H d s k hk).mp (tests k (mem_range.mpr hk))
  obtain ⟨⟨d, s⟩, hu, forever⟩ := persistent S P goodPrefixes
  have hs : 0 < s := (mem_Icc.mp (mem_product.mp hu).2).1
  refine ⟨d, fun i => W d s (i - 1), hs, ?_, ?_⟩
  · rintro (_ | i) hi
    · omega
    · rfl
  · rintro (_ | _ | k) q hi ho hq
    · omega
    · exact hq.trans (one_dvd _)
    · exact forever k q ho hq

end OMA.R_mo_282159_R1_H1_R1
