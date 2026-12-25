import OMAReductions.R_Erdos340_erdos_340_variants_cofinite_sub_R1

-- Credit: @ihor-sokoliuk

/-!
Count pairs of indices whose positive differences do not exceed a cutoff.
For the target in reductions/Erdos340.erdos_340.variants.cofinite_sub.R1.lean,
it suffices to bound the shortfall along any unbounded set of cutoffs.
The same bound then works at every cutoff, without constraining how
far out in the sequence a pair may occur.
-/

namespace OMA.R_Erdos340_erdos_340_variants_cofinite_sub_R1_H2_R1

open Finset

/-- Each positive difference of the actual greedy sequence determines
one pair of indices. -/
def H1 : Prop := StrictMono greedySidon ∧
    Set.InjOn (fun z : ℕ × ℕ => greedySidon z.2 - greedySidon z.1) {z | z.1 < z.2}

/-- Open finite pair estimate. Only arbitrarily large N are required,
and the prefix length K may depend on N. -/
def H2 : Prop := ∃ B : ℕ, ∀ M : ℕ, ∃ N ≥ M, ∃ K : ℕ,
    N ≤ B + ((range K ×ˢ range K).filter (fun z => z.1 < z.2 ∧ greedySidon z.2 - greedySidon z.1 ≤ N)).card

/-- No multiplicity correction is needed for a finite prefix. -/
theorem deficit {A : ℕ → ℕ} (mono : StrictMono A)
    (inj : Set.InjOn (fun z : ℕ × ℕ => A z.2 - A z.1) {z | z.1 < z.2}) (N K : ℕ) :
    let P := (range K ×ˢ range K).filter (fun z => z.1 < z.2 ∧ A z.2 - A z.1 ≤ N)
    P.card + ((Icc 1 N) \ P.image (fun z => A z.2 - A z.1)).card = N := by
  intro P
  let gap := fun z : ℕ × ℕ => A z.2 - A z.1
  have sub : P.image gap ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hn
    obtain ⟨_, hlt, hle⟩ := mem_filter.mp hz
    exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (mono hlt), hle⟩
  have unique : Set.InjOn gap (P : Set (ℕ × ℕ)) :=
    inj.mono fun _ hz => (mem_filter.mp hz).2.1
  have h := card_sdiff_add_card_eq_card sub
  rw [card_image_of_injOn unique, Nat.card_Icc, Nat.add_sub_cancel, add_comm] at h
  exact h

/-- An unbounded family of good cutoffs already controls every finite
collection of permanently missing positive differences. -/
theorem holes_of_frequent {A : ℕ → ℕ} (mono : StrictMono A)
    (inj : Set.InjOn (fun z : ℕ × ℕ => A z.2 - A z.1) {z | z.1 < z.2}) {B : ℕ}
    (h : ∀ M : ℕ, ∃ N ≥ M, ∃ K : ℕ, N ≤ B + ((range K ×ˢ range K).filter (fun z => z.1 < z.2 ∧ A z.2 - A z.1 ≤ N)).card) :
    ∀ s : Finset ℕ, (∀ n ∈ s, 1 ≤ n ∧ ¬ ∃ i d : ℕ, 1 ≤ d ∧ A (i+d) = A i + n) →
      s.card ≤ B := by
  intro s hs
  obtain ⟨N, hN, K, hK⟩ := h (s.sup id)
  let P := (range K ×ˢ range K).filter (fun z => z.1 < z.2 ∧ A z.2 - A z.1 ≤ N)
  have sub : s ⊆ Icc 1 N \ P.image (fun z => A z.2 - A z.1) := by
    intro n hn
    obtain ⟨hpos, hmiss⟩ := hs n hn
    have hnN : n ≤ N := (le_sup (f := id) hn).trans hN
    refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hpos, hnN⟩, ?_⟩
    intro he
    obtain ⟨⟨i,j⟩, hz, heq⟩ := mem_image.mp he
    have hij : i < j := (mem_filter.mp hz).2.1
    change A j - A i = n at heq
    apply hmiss
    refine ⟨i, j-i, by omega, ?_⟩
    rw [Nat.add_sub_of_le hij.le]
    have := mono hij
    omega
  have hcard := card_le_card sub
  have hsum := deficit mono inj N K
  change P.card + (Icc 1 N \ P.image (fun z => A z.2 - A z.1)).card = N at hsum
  change N ≤ B + P.card at hK
  omega

/-- The same B works at every cutoff. Finitely many represented values
have a common finite witness prefix, without any bound on its length. -/
theorem uniform_of_holes {A : ℕ → ℕ} {B : ℕ}
    (h : ∀ s : Finset ℕ, (∀ n ∈ s, 1 ≤ n ∧ ¬ ∃ i d : ℕ, 1 ≤ d ∧ A (i+d) = A i + n) →
      s.card ≤ B) :
    ∀ N : ℕ, ∃ K : ℕ, N ≤ B + ((range K ×ˢ range K).filter (fun z => z.1 < z.2 ∧ A z.2 - A z.1 ≤ N)).card := by
  classical
  intro N
  let R := (Icc 1 N).filter (fun n => ∃ i d : ℕ, 1 ≤ d ∧ A (i+d) = A i + n)
  have miss : (Icc 1 N \ R).card ≤ B := by
    apply h
    intro n hn
    obtain ⟨hin, hout⟩ := mem_sdiff.mp hn
    exact ⟨(mem_Icc.mp hin).1, fun he => hout (mem_filter.mpr ⟨hin, he⟩)⟩
  have witness (n : ℕ) (hn : n ∈ R) : ∃ i d : ℕ, 1 ≤ d ∧ A (i+d) = A i + n :=
    (mem_filter.mp hn).2
  choose! i d hd he using witness
  let K := R.sup (fun n => i n + d n) + 1
  let P := (range K ×ˢ range K).filter (fun z => z.1 < z.2 ∧ A z.2 - A z.1 ≤ N)
  have sub : R ⊆ P.image (fun z => A z.2 - A z.1) := by
    intro n hn
    have hlt : i n + d n < K :=
      Nat.lt_succ_of_le (le_sup (f := fun n => i n + d n) hn)
    have hpos := hd n hn
    have hnN := (mem_Icc.mp (mem_filter.mp hn).1).2
    have gap : A (i n + d n) - A (i n) = n := by rw [he n hn, Nat.add_sub_cancel_left]
    exact mem_image.mpr ⟨(i n, i n + d n), mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr (by change i n < K; omega), mem_range.mpr hlt⟩,
        by change i n < i n + d n; omega, gap.le.trans hnN⟩, gap⟩
  have hcard : R.card ≤ P.card := (card_le_card sub).trans card_image_le
  have hsum := card_sdiff_add_card_eq_card (show R ⊆ Icc 1 N from filter_subset _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hsum
  exact ⟨K, hsum.symm.le.trans (Nat.add_le_add miss hcard)⟩

/-- Passing from unboundedly many cutoffs to all cutoffs preserves
the exact additive constant. -/
theorem sparse_iff_uniform {A : ℕ → ℕ} (mono : StrictMono A)
    (inj : Set.InjOn (fun z : ℕ × ℕ => A z.2 - A z.1) {z | z.1 < z.2}) (B : ℕ) :
    (∀ M : ℕ, ∃ N ≥ M, ∃ K : ℕ, N ≤ B + ((range K ×ˢ range K).filter (fun z => z.1 < z.2 ∧ A z.2 - A z.1 ≤ N)).card) ↔
    ∀ N : ℕ, ∃ K : ℕ, N ≤ B + ((range K ×ˢ range K).filter (fun z => z.1 < z.2 ∧ A z.2 - A z.1 ≤ N)).card :=
  ⟨fun h => uniform_of_holes (holes_of_frequent mono inj h),
    fun h M => ⟨M, le_rfl, h M⟩⟩

theorem equivalent (sidon : H1) : H2 ↔ OMA.R_Erdos340_erdos_340_variants_cofinite_sub_R1.H2 := by
  constructor
  · rintro ⟨B, hB⟩
    let holes := {n : ℕ | 1 ≤ n ∧ ¬ ∃ i d : ℕ, 1 ≤ d ∧ greedySidon (i+d) = greedySidon i + n}
    have fin : holes.Finite := by
      by_contra h
      obtain ⟨s, hs, hcard⟩ := (show holes.Infinite from h).exists_subset_card_eq (B+1)
      have := holes_of_frequent sidon.1 sidon.2 hB s (fun _ hn => hs hn)
      omega
    obtain ⟨m, hm⟩ := fin.bddAbove
    refine ⟨m+1, fun n hn => ?_⟩
    by_contra hmiss
    have := hm (show n ∈ holes from ⟨by omega, hmiss⟩)
    omega
  · rintro ⟨m, hm⟩
    refine ⟨m, (sparse_iff_uniform sidon.1 sidon.2 m).mpr (uniform_of_holes ?_)⟩
    intro s hs
    have sub : s ⊆ range m := by
      intro n hn
      exact mem_range.mpr (lt_of_not_ge fun h => (hs n hn).2 (hm n h))
    exact (card_le_card sub).trans_eq (card_range _)

theorem main : H1 → H2 → OMA.R_Erdos340_erdos_340_variants_cofinite_sub_R1.H2 :=
  fun sidon => (equivalent sidon).mp

end OMA.R_Erdos340_erdos_340_variants_cofinite_sub_R1_H2_R1
