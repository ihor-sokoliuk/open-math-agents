import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H2_R2

/-!
Credit: @ihor-sokoliuk. Count ordered pairs of earlier neighbors. The first
and last vertices together improve the bound from the degree sum by four.
-/

namespace OMA.EarlierPairs

open SimpleGraph Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma double_count (r : Fin n → ℕ) (inj : Function.Injective r) :
    let P := fun v => (G.neighborFinset v).filter (fun u => r u < r v)
    2*(∑ v, (P v).card) = ∑ v, G.degree v := by
  intro P
  let Q := fun v => (G.neighborFinset v).filter (fun u => r v < r u)
  have split (v) : (P v).card + (Q v).card = G.degree v := by
    have eq : Q v = (G.neighborFinset v).filter (fun u => ¬ r u < r v) := by
      ext u
      simp only [Q, mem_filter]
      constructor
      · exact fun h => ⟨h.1, not_lt.mpr h.2.le⟩
      · rintro ⟨e, h⟩
        have ne := ((G.mem_neighborFinset _ _).mp e).ne
        exact ⟨e, lt_of_le_of_ne (not_lt.mp h) (fun hr => ne (inj hr))⟩
    rw [eq]
    unfold P
    rw [card_filter_add_card_filter_not, card_neighborFinset_eq_degree]
  have pair : (∑ v, (P v).card) = ∑ v, (Q v).card := by
    calc
      _ = ∑ v, ∑ u, if G.Adj v u ∧ r u < r v then 1 else (0 : ℕ) := by
        apply sum_congr rfl
        intro v _
        rw [sum_boole]
        congr 1
        ext u
        simp [P]
      _ = ∑ u, (Q u).card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro u _
        simp only [sum_boole, Nat.cast_id]
        apply congrArg Finset.card
        ext v
        simp [Q, G.adj_comm]
  rw [two_mul, ← (show (∑ v, (P v).card) + (∑ v, (Q v).card) = ∑ v, G.degree v by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun v _ => split v))]
  rw [pair]

lemma distinct_pairs (r : Fin n → ℕ)
    (codeg : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) :
    let P := fun v => (G.neighborFinset v).filter (fun u => r u < r v)
    (univ.biUnion (fun v => (P v).offDiag)).card = ∑ v, (P v).offDiag.card := by
  intro P
  apply card_biUnion
  intro v _ w _ ne
  apply Finset.disjoint_left.mpr
  intro z hv hw
  obtain ⟨a, b, _⟩ := mem_offDiag.mp hv
  obtain ⟨c, d, diff⟩ := mem_offDiag.mp hw
  have ha : z.1 ∈ G.neighborFinset v ∩ G.neighborFinset w :=
    mem_inter.mpr ⟨(mem_filter.mp a).1, (mem_filter.mp c).1⟩
  have hb : z.2 ∈ G.neighborFinset v ∩ G.neighborFinset w :=
    mem_inter.mpr ⟨(mem_filter.mp b).1, (mem_filter.mp d).1⟩
  exact diff (card_le_one.mp (codeg v w ne) _ ha _ hb)

lemma mass (r : Fin n → ℕ) (pos : 0 < n) (deg : 3 ≤ G.minDegree)
    (inj : Function.Injective r) :
    let P := fun v => (G.neighborFinset v).filter (fun u => r u < r v)
    2*(∑ v, (P v).card) + 4 ≤ (∑ v, (P v).offDiag.card) + 2*n := by
  intro P
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, pos⟩, mem_univ _⟩
  obtain ⟨a, _, least⟩ := exists_min_image univ r ne
  obtain ⟨b, _, most⟩ := exists_max_image univ r ne
  have pa : (P a).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    exact not_lt.mpr (least u (mem_univ u)) (mem_filter.mp hu).2
  have pb : 3 ≤ (P b).card := by
    have eq : P b = G.neighborFinset b := by
      ext u
      refine ⟨fun h => (mem_filter.mp h).1, fun h => mem_filter.mpr ⟨h, ?_⟩⟩
      have ne := ((G.mem_neighborFinset _ _).mp h).ne
      exact lt_of_le_of_ne (most u (mem_univ _)) (fun he => ne (inj he.symm))
    rw [eq, card_neighborFinset_eq_degree]
    exact deg.trans (G.minDegree_le_degree b)
  have ab : a ≠ b := by rintro rfl; omega
  have localBound (v : Fin n) :
      2*(P v).card + (if v=a then 2 else 0) + (if v=b then 2 else 0)
      ≤ (P v).offDiag.card + 2 := by
    rw [offDiag_card]
    by_cases h : v = a
    · subst v
      simp [pa, ab]
    by_cases h' : v = b
    · subst v
      simp only [h, ↓reduceIte, add_zero]
      have hh := Nat.mul_le_mul_right (P b).card pb
      omega
    simp only [h, h', ↓reduceIte, add_zero]
    rcases lt_or_ge (P v).card 3 with lt|ge
    · interval_cases hc : (P v).card <;> decide
    · have hh := Nat.mul_le_mul_right (P v).card ge
      omega
  have total := sum_le_sum (s := univ) (fun v _ => localBound v)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib] at total
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at total
  omega

end OMA.EarlierPairs

open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H1_R1_H2_R2.H2 := by
  intro n G inst r pos deg inj codeg P
  have total := OMA.EarlierPairs.mass G r pos deg inj
  have orient := OMA.EarlierPairs.double_count G r inj
  have free := OMA.EarlierPairs.distinct_pairs G r codeg
  have low : 3*n + (univ.filter (fun v => 4 ≤ G.degree v)).card ≤ ∑ v, G.degree v := by
    have h (v : Fin n) : 3 + (if 4 ≤ G.degree v then 1 else 0) ≤ G.degree v := by
      have := deg.trans (G.minDegree_le_degree v)
      split <;> omega
    have s := sum_le_sum (s := univ) (fun v _ => h v)
    rw [sum_add_distrib, sum_boole] at s
    simpa [mul_comm] using s
  dsimp only at total orient free
  unfold P
  rw [free]
  omega

