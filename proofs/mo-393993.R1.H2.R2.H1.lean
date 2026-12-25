import OMAReductions.R_mo_393993_R1_H2_R2

-- Credit: @ihor-sokoliuk

/-! # Indexing the failed decimal tests

@AlAntonov's public notes on mo-393993.R1.H2 counted ordered digit patterns
and gave a sufficient witness. We construct a disjoint union of concrete
lists, use padded base-nine expansions for unique indices, prove exact
membership, and bound the fraction of possible blocks at the assigned q.
These are counts of blocks, without any distribution assumption on n!. -/

namespace OMA.DecimalBlocks

lemma split_hit (d : ℕ) (L : List ℕ) :
    (∃ (i x : ℕ) (t : List ℕ), (d :: L).drop i = x :: t ∧ x ≠ 0 ∧ 0 ∈ t) ↔
    (d ≠ 0 ∧ 0 ∈ L) ∨ (∃ (i x : ℕ) (t : List ℕ), L.drop i = x :: t ∧ x ≠ 0 ∧ 0 ∈ t) := by
  constructor
  · rintro ⟨(_ | i), x, t, h, hx, ht⟩
    · simp only [List.drop_zero, List.cons.injEq] at h
      exact .inl ⟨h.1.symm ▸ hx, h.2.symm ▸ ht⟩
    · exact .inr ⟨i, x, t, by simpa using h, hx, ht⟩
  · rintro (⟨hd, hL⟩ | ⟨i, x, t, hi, hx, ht⟩)
    · exact ⟨0, d, L, rfl, hd, hL⟩
    · exact ⟨i+1, x, t, by simpa using hi, hx, ht⟩

/-- Every hit includes an adjacent hit, with the order reversed in print. -/
lemma adjacent (L : List ℕ) :
    (∃ (i d : ℕ) (t : List ℕ), L.drop i = d :: t ∧ d ≠ 0 ∧ 0 ∈ t) ↔
      ∃ (i d : ℕ) (t : List ℕ), L.drop i = d :: 0 :: t ∧ d ≠ 0 := by
  constructor
  · induction L with
    | nil => simp
    | cons d L ih =>
      rw [split_hit]
      have lift (h : ∃ (i x : ℕ) (t : List ℕ), L.drop i = x :: t ∧ x ≠ 0 ∧ 0 ∈ t) :
          ∃ (i x : ℕ) (t : List ℕ), (d :: L).drop i = x :: 0 :: t ∧ x ≠ 0 := by
        obtain ⟨i, x, t, hi, hx⟩ := ih h
        exact ⟨i+1, x, t, by simpa using hi, hx⟩
      rintro (⟨hd, hL⟩ | h)
      · cases L with
        | nil => simp at hL
        | cons x t =>
          by_cases hx : x = 0
          · exact ⟨0, d, t, by simp [hx], hd⟩
          · exact lift ⟨0, x, t, rfl, hx, (List.mem_cons.mp hL).resolve_left (Ne.symm hx)⟩
      · exact lift h
  · rintro ⟨i, d, t, hi, hd⟩
    exact ⟨i, d, 0 :: t, hi, hd, by simp⟩

lemma ordered (L : List ℕ) :
    (¬ ∃ (i d : ℕ) (t : List ℕ), L.drop i = d :: t ∧ d ≠ 0 ∧ 0 ∈ t) ↔
    ∃ (z : ℕ) (u : List ℕ), L = List.replicate z 0 ++ u.map Nat.succ := by
  constructor
  · induction L with
    | nil => exact fun _ => ⟨0, [], rfl⟩
    | cons d L ih =>
      rw [split_hit, not_or]
      rintro ⟨head, tail⟩
      obtain ⟨z, u, rfl⟩ := ih tail
      cases d with
      | zero => exact ⟨z+1, u, by simp [List.replicate_succ]⟩
      | succ d =>
        cases z with
        | zero => exact ⟨0, d :: u, by simp⟩
        | succ z => exact (head ⟨Nat.succ_ne_zero d, by simp [List.replicate_succ]⟩).elim
  · rintro ⟨z, u, rfl⟩
    induction z with
    | zero =>
      simp only [List.replicate_zero, List.nil_append]
      rintro ⟨i, d, t, hi, _, ht⟩
      have hz : 0 ∈ u.map Nat.succ :=
        List.mem_of_mem_drop (hi.symm ▸ List.mem_cons_of_mem _ ht : 0 ∈ (u.map Nat.succ).drop i)
      simp at hz
    | succ z ih =>
      rw [List.replicate_succ, List.cons_append, split_hit, not_or]
      exact ⟨fun h => h.1 rfl, ih⟩

/-- The number of low zeros can be recovered directly from a code word. -/
lemma zeros (z : ℕ) (u : List ℕ) :
    ((List.replicate z 0 ++ u.map Nat.succ).takeWhile (· == 0)).length = z := by
  induction z with
  | zero => cases u <;> simp
  | succ z ih => simp [List.replicate_succ]

lemma count (r : ℕ) :
    (let B := (Finset.range r).biUnion fun z =>
      (Finset.range (9 ^ (r-z))).image fun a =>
        List.replicate z 0 ++ (Nat.digitsAppend 9 (r-z) a).map Nat.succ
     B.card) = ∑ i ∈ Finset.range r, 9^(i+1) := by
  let F (z : ℕ) := (Finset.range (9^(r-z))).image fun a =>
    List.replicate z 0 ++ (Nat.digitsAppend 9 (r-z) a).map Nat.succ
  have disj : (Finset.range r : Set ℕ).PairwiseDisjoint F := by
    intro z _ w _ hne
    refine Finset.disjoint_left.mpr ?_
    intro L hz hw
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hw
    apply hne
    have h := congrArg (fun l : List ℕ => (l.takeWhile (· == 0)).length) (hi.trans hj.symm)
    simpa only [zeros] using h
  have card (z : ℕ) : (F z).card = 9^(r-z) := by
    unfold F
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    have eq := List.append_cancel_left h
    exact (Nat.bijOn_digitsAppend (by decide : 1 < 9) (r-z)).injOn
      (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (List.map_injective_iff.mpr Nat.succ_injective eq)
  change ((Finset.range r).biUnion F).card = _
  rw [Finset.card_biUnion disj, ← Finset.sum_range_reflect (fun i => 9^(i+1)) r]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [card]
  have := Finset.mem_range.mp hi
  rw [show r - 1 - i + 1 = r-i by omega]

lemma sparse {n : ℕ} (hn : 100000000 < n) :
    let r := 32 * (Nat.log 10 n + 1)
    let B := (Finset.range r).biUnion fun z =>
      (Finset.range (9 ^ (r-z))).image fun a =>
        List.replicate z 0 ++ (Nat.digitsAppend 9 (r-z) a).map Nat.succ
    10 * n * B.card ≤ 10^r := by
  let j := Nat.log 10 n + 1
  have hc (k : ℕ) : (∑ i ∈ Finset.range k, (9 : ℕ)^(i+1)) ≤ 2*9^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have hcard := count (32*j)
  dsimp only at hcard ⊢
  rw [hcard]
  have hj : 5 ≤ j := by
    have h4 : 4 ≤ Nat.log 10 n :=
      Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
    exact Nat.succ_le_succ h4
  have hpow : 20 ≤ (2 : ℕ)^j := by
    exact le_trans (by decide : 20 ≤ 2^5) (Nat.pow_le_pow_right (by decide) hj)
  calc
    _ ≤ 10 * 10^j * (2 * 9^(32*j)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1 < 10) n).le)
        (hc _)
    _ = 20 * 10^j * (9^32)^j := by rw [pow_mul]; ring
    _ ≤ 2^j * 10^j * (9^32)^j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow)
    _ = (2 * 10 * 9^32)^j := by rw [mul_pow, mul_pow]
    _ ≤ (10^32)^j := by
      exact Nat.pow_le_pow_left (by norm_num : 2 * 10 * 9^32 ≤ 10^32) _
    _ = _ := by rw [← pow_mul]

end OMA.DecimalBlocks

open OMA.DecimalBlocks

theorem OMA.solution : OMA.R_mo_393993_R1_H2_R2.H1 := by
  intro r L hlen hb hn
  dsimp only
  rw [ordered]
  constructor
  · intro h
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz
    exact ⟨z, _, ha.symm⟩
  · rintro ⟨z, u, hu⟩
    have hlen' : z + u.length = r := by
      simpa only [hu, List.length_append, List.length_replicate, List.length_map] using hlen
    have hzr : z < r := by
      by_contra! h
      have he : u = [] := List.length_eq_zero_iff.mp (by omega)
      obtain ⟨d, hd, hd0⟩ := hn
      simp [hu, he, hd0] at hd
    have hlenU : u.length = r - z := by omega
    have small (x : ℕ) (hx : x ∈ u) : x < 9 := by
      have h := hb x.succ (by
        rw [hu]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
      omega
    obtain ⟨a, ha, heq⟩ := (Nat.bijOn_digitsAppend (by decide : 1 < 9) (r-z)).surjOn
      (show u ∈ {l : List ℕ | l.length = r-z ∧ ∀ x ∈ l, x < 9} from ⟨hlenU, small⟩)
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_range.mpr hzr,
      Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, by rw [heq, hu]⟩⟩
