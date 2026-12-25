import OMAReductions.R_oeis_a055176_R2_H1_R1

-- Credit: @ihor-sokoliuk

/-! # Two counts of the cumulative excess in A055176

The first sums the clipped lengths of forward rank intervals. The
second sums the delays of missing labels, stopping the clock at T if
a label is still absent. Both use the parent's first-occurrence lemmas
and do not assume that every positive label occurs. -/

open Finset OMA.S_oeis_a055176 OMA.R_oeis_a055176_R2

namespace OMA.RankWindows

def N (t : ℕ) : ℕ := (stage t).toFinset.card

noncomputable def τ (r : ℕ) : ℕ := sInf {t : ℕ | r ≤ N t}

lemma population_length (t : ℕ) : N t = (stage t).eraseDups.length := by
  have eq : (stage t).eraseDups.toFinset = (stage t).toFinset := by ext; simp
  rw [N, ← eq, List.toFinset_card_of_nodup (distinct_list _)]

lemma population_mono : Monotone N := fun _ _ le => card_le_card (nested le)

lemma reaches (r t : ℕ) : τ r ≤ t ↔ r ≤ N t := by
  let S := {j : ℕ | r ≤ N j}
  have hr : r ≤ N r := by rw [population_length]; exact long_enough _
  have h : r ≤ N (sInf S) := Nat.sInf_mem (s := S) ⟨r,hr⟩
  exact ⟨fun le => h.trans (population_mono le), fun le => Nat.sInf_le (s := S) le⟩

/-- Interchange a finite rank sum with the time sum, including empty
intervals and ranks born exactly at T. -/
lemma windows (R : Finset ℕ) (b e : ℕ → ℕ) (T : ℕ) :
    (∑ t ∈ range T, (R.filter fun i => b i ≤ t ∧ t < e i).card) =
      ∑ i ∈ R, (min T (e i) - b i) := by
  simp_rw [Finset.card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have eq : ((range T).filter fun t => b i ≤ t ∧ t < e i) = Ico (b i) (min T (e i)) := by
    ext t
    simp only [mem_filter, mem_range, mem_Ico, lt_min_iff]
    tauto
  rw [← Finset.card_filter, eq, Nat.card_Ico]

lemma rank_label {i t : ℕ} (hi : 1 ≤ i) (hit : i ≤ N t) : a i ∈ stage t := by
  cases i with
  | zero => omega
  | succ j =>
    rw [population_length] at hit
    rw [read_at t j hit]
    exact List.mem_eraseDups.mp (List.getElem_mem _)

/-- A positive clipped length is witnessed precisely at the first stage
remaining after the time margin has elapsed. -/
lemma survives_iff (i T D K : ℕ) :
    0 < min T (τ (a i - D)) - τ i - K ↔
      τ i + K < T ∧ N (τ i + K) + D < a i := by
  have h := reaches (a i - D) (τ i + K)
  omega

/-- A nonseed label above the moving margin has to be born late enough
to pay both for the margin and the population growth while it waits. -/
lemma late_rank {i T D K : ℕ} (hi : 1 ≤ i) (hD : 1 ≤ D)
    (h : 0 < min T (τ (a i - D)) - τ i - K) :
    i + D < a i ∧ N (τ i + K) - N (τ i) + D < τ i := by
  have hb := (reaches i (τ i)).mp le_rfl
  have hg := population_mono (Nat.le_add_right (τ i) K)
  have hx := ((survives_iff i T D K).mp h).2
  obtain ⟨j, hj, y, _, he⟩ := origin (τ i) (a i) (rank_label hi hb) (by omega)
  have hcount : (stage j).count y ≤ j+1 + N j := upper_count _ _
  have hmono := population_mono hj.le
  omega

lemma rank_count {t T : ℕ} (ht : t ≤ T) (D : ℕ) :
    ((stage t).toFinset.filter fun x => N t + D < x).card =
    ((Icc 1 (N T)).filter fun i => τ i ≤ t ∧ t < τ (a i - D)).card := by
  let R := (Icc 1 (N T)).filter fun i => τ i ≤ t ∧ t < τ (a i - D)
  have bridge (i : ℕ) : i ∈ R ↔ 1 ≤ i ∧ i ≤ N t ∧ N t + D < a i := by
    have h := population_mono ht
    have stop : t < τ (a i - D) ↔ ¬ a i - D ≤ N t := by rw [← not_le, reaches]
    simp only [R, mem_filter, mem_Icc, stop, reaches]
    omega
  have inj : Set.InjOn a R := injects.mono (fun i hi => ((bridge i).mp hi).1)
  have eq : R.image a = ((stage t).toFinset.filter fun x => N t + D < x) := by
    ext x
    rw [mem_image, mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨h1, h2, h3⟩ := (bridge i).mp hi
      exact ⟨rank_label h1 h2, h3⟩
    · rintro ⟨hm, hgt⟩
      obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (List.mem_eraseDups.mpr hm)
      have ha := (read_at t j hj).trans he
      refine ⟨j+1, (bridge _).mpr ⟨Nat.succ_pos _, ?_, ?_⟩, ha⟩
      · rw [population_length]
        exact hj
      · rwa [ha]
  rw [← eq, card_image_of_injOn inj]

/-- Use T as a sentinel, so this is defined even for missing labels. -/
noncomputable def first (T x : ℕ) : ℕ := sInf (insert T {j : ℕ | x ∈ stage j})

lemma first_le (T x : ℕ) : first T x ≤ T :=
  Nat.sInf_le (s := insert T {j : ℕ | x ∈ stage j}) (Set.mem_insert _ _)

lemma seen {t T : ℕ} (ht : t < T) (x : ℕ) : first T x ≤ t ↔ x ∈ stage t := by
  let S := insert T {j : ℕ | x ∈ stage j}
  constructor
  · intro h
    have hmem : first T x ∈ S := Nat.sInf_mem (s := S) ⟨T,Set.mem_insert _ _⟩
    rcases Set.mem_insert_iff.mp hmem with eq | mem
    · omega
    · exact persists h mem
  · intro h
    exact Nat.sInf_le (s := S) (Set.mem_insert_iff.mpr (Or.inr h))

lemma missing_count {t T : ℕ} (ht : t < T) :
    ((stage t).toFinset.filter fun x => N t < x).card =
      ((Icc 1 (N T)).filter fun x => τ x ≤ t ∧ t < first T x).card := by
  have diff : ((stage t).toFinset.filter fun x => N t < x) =
      (stage t).toFinset \ Icc 1 (N t) := by
    ext x
    simp only [mem_filter, List.mem_toFinset, mem_sdiff, mem_Icc]
    by_cases h : x ∈ stage t
    · have := positive t x h
      simp [h, this]
    · simp [h]
  have missing : ((Icc 1 (N T)).filter fun x => τ x ≤ t ∧ t < first T x) =
      Icc 1 (N t) \ (stage t).toFinset := by
    ext x
    have stop : t < first T x ↔ x ∉ stage t := by rw [← not_le, seen ht]
    have h := population_mono ht.le
    simp only [mem_filter, mem_Icc, mem_sdiff, List.mem_toFinset, reaches, stop]
    constructor
    · exact fun ⟨⟨lo, _⟩, hi, miss⟩ => ⟨⟨lo,hi⟩,miss⟩
    · exact fun ⟨⟨lo, hi⟩, miss⟩ => ⟨⟨lo,hi.trans h⟩,hi,miss⟩
  rw [diff, missing]
  exact card_sdiff_comm (by simp [N])

theorem missing_formula (T : ℕ) :
    (∑ t ∈ range T, ((stage t).toFinset.filter fun x => N t < x).card) =
      ∑ x ∈ Icc 1 (N T), (first T x - τ x) := by
  calc
    _ = ∑ t ∈ range T, ((Icc 1 (N T)).filter fun x => τ x ≤ t ∧ t < first T x).card :=
      sum_congr rfl (fun _ ht => missing_count (mem_range.mp ht))
    _ = _ := by
      rw [windows]
      exact sum_congr rfl (fun x _ => by rw [min_eq_right (first_le T x)])

end OMA.RankWindows

open OMA.RankWindows

theorem OMA.solution : OMA.R_oeis_a055176_R2_H1_R1.H1 := by
  intro T D
  calc
    _ = ∑ t ∈ range T, ((Icc 1 (N T)).filter fun i => τ i ≤ t ∧ t < τ (a i - D)).card :=
      sum_congr rfl (fun _ ht => rank_count (mem_range.mp ht).le D)
    _ = _ := windows (Icc 1 (N T)) τ (fun i => τ (a i - D)) T
