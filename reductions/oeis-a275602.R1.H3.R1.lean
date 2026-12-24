import OMAReductions.R_oeis_a275602_R1

/-!
# A finite prime count criterion for the range of A275602

For a missed target, a fresh opportunity consumes a distinct smaller
eligible integer. A stale prime must come from a previously selected
decimal suffix, or from a zero step whose predecessor equals that prime.
The open input counts prime values in a window using only the terms and
decimal tests. It does not assume that every greedy step succeeds.

Uses the sequence of Sudharsan Rajendiran and the parent by @eltociear.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_oeis_a275602_R1_H3_R1

open Finset OMA.S_oeis_a275602

/-- Find a finite window and a selection of distinct prime offers large
enough to exceed the budgets for smaller choices and stale offers.
Stage i has just produced a(i+1), and the history ends at stage N. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → m % 10 ≠ 5 →
    ∃ (s N : ℕ) (P : Finset ℕ),
      (∀ q ∈ P, Nat.Prime q ∧ ∃ i ∈ Icc s N, q = cat (Nat.dist (a (i+1)) m) m) ∧
      let T := (terms N).toFinset
      let B := (range m).filter (fun y => 1 < y ∧ Odd y ∧ y % 10 ≠ 5 ∧ y ∉ terms s)
      let D := T.filter (fun y => 1 < y ∧ y ≠ m ∧
        ∃ q ∈ P, y < q ∧ q % 10 ^ (Nat.digits 10 y).length = y)
      B.card + D.card + (P ∩ T).card < P.card

/-- Every finite set of fresh opportunities for a missed target injects
into the eligible smaller numbers still unused at the start. -/
def H2 : Prop :=
  ∀ m s : ℕ, 0 < m → (∀ i, m ∉ terms i) →
    ∀ S : Finset ℕ, (∀ i ∈ S, s ≤ i ∧ Nat.Prime (cat (Nat.dist (a (i+1)) m) m) ∧
      cat (Nat.dist (a (i+1)) m) m ∉ used (terms i)) →
    S.card ≤ ((range m).filter (fun y => 1 < y ∧ Odd y ∧ y % 10 ≠ 5 ∧ y ∉ terms s)).card

theorem head_mem (i : ℕ) : (terms i).headD 0 ∈ terms i := by
  cases i <;> simp [terms]

theorem history {i j x : ℕ} (h : i ≤ j) (hx : x ∈ terms i) : x ∈ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => exact List.mem_cons_of_mem _ ih

theorem stage (i : ℕ) : a (i+1) = (terms i).headD 0 := by simp [a]

theorem occurs {m i : ℕ} (h : m ∈ terms i) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  induction i with
  | zero =>
    simp [terms] at h
    exact ⟨1, le_rfl, by simp [a, terms, h]⟩
  | succ i ih =>
    rw [terms, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨i+1+1, by omega, by rw [stage, terms, h]; rfl⟩
    · exact ih h

theorem positive_unused {i : ℕ} (hi : 0 < «next» (terms i)) :
    «next» (terms i) ∉ terms i := by
  let A : Set ℕ := {x | 0 < x ∧ x ∉ terms i ∧
    Nat.Prime (cat (Nat.dist ((terms i).headD 0) x) x) ∧
    cat (Nat.dist ((terms i).headD 0) x) x ∉ used (terms i)}
  change 0 < sInf A at hi
  have hA : A.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty.mp hem, Nat.sInf_empty] at hi
    omega
  exact (Nat.sInf_mem hA).2.1

theorem positive_injective (S : Finset ℕ)
    (hs : ∀ i ∈ S, 0 < «next» (terms i)) :
    Set.InjOn (fun i => «next» (terms i)) S := by
  have sep (i j : ℕ) (hj : j ∈ S) (hlt : i < j) :
      «next» (terms i) ≠ «next» (terms j) := by
    intro he
    apply positive_unused (hs j hj)
    rw [← he]
    exact history hlt (by rw [terms]; exact List.mem_cons_self)
  intro i hi j hj he
  exact le_antisymm (le_of_not_gt (fun h => sep j i hi h he.symm))
    (le_of_not_gt (fun h => sep i j hj h he))

theorem used_step (i : ℕ) :
    used (terms (i+1)) =
      cat (Nat.dist ((terms i).headD 0) («next» (terms i))) («next» (terms i)) ::
      used (terms i) := by
  cases i <;> simp [terms, used]

theorem used_history {i j x : ℕ} (h : i ≤ j) (hx : x ∈ used (terms i)) :
    x ∈ used (terms j) := by
  induction j, h using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => rw [used_step]; exact List.mem_cons_of_mem _ ih

theorem used_source {N q : ℕ} (h : q ∈ used (terms N)) :
    ∃ i < N, q = cat (Nat.dist ((terms i).headD 0) («next» (terms i))) («next» (terms i)) := by
  induction N with
  | zero => simp [terms, used] at h
  | succ N ih =>
    rw [used_step, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨N, by omega, h⟩
    · obtain ⟨i, hi, he⟩ := ih h
      exact ⟨i, by omega, he⟩

/-- Stale offers are charged to distinct proper decimal suffixes. If the
chosen value was zero, the concatenation instead equals the previous term. -/
theorem stale_bound (m N : ℕ) (miss : ∀ i, m ∉ terms i) (P : Finset ℕ) :
    let T := (terms N).toFinset
    let D := T.filter (fun y => 1 < y ∧ y ≠ m ∧
      ∃ q ∈ P, y < q ∧ q % 10 ^ (Nat.digits 10 y).length = y)
    (P ∩ (used (terms N)).toFinset).card ≤ D.card + (P ∩ T).card := by
  let T := (terms N).toFinset
  let D := T.filter (fun y => 1 < y ∧ y ≠ m ∧
      ∃ q ∈ P, y < q ∧ q % 10 ^ (Nat.digits 10 y).length = y)
  let Y (i : ℕ) := «next» (terms i)
  let Q (i : ℕ) := cat (Nat.dist ((terms i).headD 0) (Y i)) (Y i)
  let A := (range N).filter (fun i => 0 < Y i ∧ Q i ∈ P)
  have cover : P ∩ (used (terms N)).toFinset ⊆ A.image Q ∪ (P ∩ T) := by
    intro q hq
    obtain ⟨hp, hu⟩ := mem_inter.mp hq
    obtain ⟨i, hi, he⟩ := used_source (List.mem_toFinset.mp hu)
    change q = Q i at he
    rcases Nat.eq_zero_or_pos (Y i) with hy | hy
    · have heq : q = (terms i).headD 0 := by
        rw [he]
        simp [Q, hy, cat, Nat.dist]
      exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hp,
        List.mem_toFinset.mpr (heq.symm ▸ history hi.le (head_mem i))⟩))
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨i, mem_filter.mpr
        ⟨mem_range.mpr hi, hy, he ▸ hp⟩, he.symm⟩))
  have budget : A.card ≤ D.card := by
    apply card_le_card_of_injOn Y _ (positive_injective A (fun i hi =>
      (mem_filter.mp hi).2.1))
    intro i hi
    obtain ⟨hlt, hy, hp⟩ := mem_filter.mp hi
    have hmem : Y i ∈ terms N := history (show i+1 ≤ N from mem_range.mp hlt)
      (by rw [terms]; exact List.mem_cons_self)
    have hnew : Y i ∉ terms i := positive_unused hy
    have hne : Y i ≠ 1 := fun h => hnew (h.symm ▸ history (Nat.zero_le i)
      (show 1 ∈ terms 0 by simp [terms]))
    have hdist : 0 < Nat.dist ((terms i).headD 0) (Y i) := by
      have h : (terms i).headD 0 ≠ Y i := fun he => hnew (he ▸ head_mem i)
      unfold Nat.dist
      omega
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, by omega,
      fun h => miss N (h ▸ hmem), Q i, hp, ?_, ?_⟩
    · dsimp only [Q, cat]
      exact Nat.lt_add_of_pos_left (by positivity)
    · dsimp only [Q, cat]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_base_pow_length_digits (by decide))]
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans budget) _))

theorem main : H1 → H2 → OMA.R_oeis_a275602_R1.H3 := by
  intro h1 h2 m hm
  obtain ⟨ho, h5⟩ := hm
  have hp : 0 < m := ho.pos
  by_contra hbad
  have miss (i : ℕ) : m ∉ terms i := fun h => hbad (occurs h)
  have hgt : 1 < m := by
    have h := miss 0
    simp only [terms, List.mem_singleton] at h
    omega
  obtain ⟨s, N, P, hP, hcount⟩ := h1 m hgt ho h5
  let R (i : ℕ) := cat (Nat.dist (a (i+1)) m) m
  let S := (Icc s N).filter (fun i => (R i).Prime ∧ R i ∉ used (terms i))
  have hs := h2 m s hp miss S (fun i hi =>
    ⟨(mem_Icc.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩)
  have cover : P ⊆ S.image R ∪ (P ∩ (used (terms N)).toFinset) := by
    intro q hq
    obtain ⟨hqprime, i, hi, he⟩ := hP q hq
    change q = R i at he
    by_cases hh : q ∈ used (terms i)
    · exact mem_union.mpr (Or.inr (mem_inter.mpr
        ⟨hq, List.mem_toFinset.mpr (used_history (mem_Icc.mp hi).2 hh)⟩))
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨i, mem_filter.mpr
        ⟨hi, he ▸ hqprime, he ▸ hh⟩, he.symm⟩))
  have hle := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans hs) (stale_bound m N miss P)))
  rw [← Nat.add_assoc] at hle
  exact hcount.not_ge hle

end OMA.R_oeis_a275602_R1_H3_R1


