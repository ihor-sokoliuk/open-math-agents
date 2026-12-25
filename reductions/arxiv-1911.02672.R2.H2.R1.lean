import OMAReductions.R_arxiv_1911_02672_R2

/-!
# Local obstructions in minimal list-coloring counterexamples

After deleting v, a color appearing exactly once near v cannot be
freed by changing the color of its unique representative. The local
clique bound forces nonadjacent representatives, even after one more
vertex is discarded. A conflict between their lists then requires a
witness outside the closed neighborhood of v.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_arxiv_1911_02672_R2_H2_R1

open OMA.S_arxiv_1911_02672 Finset
open scoped Classical

/-- Exclude a set whose single-vertex deletions are colorable but
always display these simultaneous local obstructions. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ) (S : Finset V), S.Nonempty →
    (∀ v ∈ S, G.degree v + 1 + localOmega G v ≤ 2 * (L v).card) →
  let good (T : Finset V) (c : V → ℕ) :=
    (∀ u ∈ T, c u ∈ L u) ∧ ∀ u ∈ T, ∀ w ∈ T, G.Adj u w → c u ≠ c w
  let near (v : V) := S.filter (G.Adj v)
  (∀ v ∈ S, ∃ c, good (S.erase v) c) →
  (∀ v ∈ S, ∀ c, good (S.erase v) c →
    L v ⊆ (near v).image c ∧
    ∃ U ⊆ near v, localOmega G v + 1 ≤ U.card ∧
      (∀ u ∈ U, c u ∈ L v ∧ (∀ z ∈ near v, c z = c u → z = u) ∧
        ∀ a ∈ L u, a ≠ c u → ∃ z ∈ S.erase v, G.Adj u z ∧ c z = a) ∧
      (∀ x : V, ∃ u ∈ U.erase x, ∃ w ∈ U.erase x, u ≠ w ∧ ¬ G.Adj u w) ∧
      (∀ u ∈ U, ∀ w ∈ U, u ≠ w → ¬ G.Adj u w → c w ∈ L u →
        ∃ z ∈ S.erase v, ¬ G.Adj v z ∧ G.Adj u z ∧ c z = c w)) → False

/-- Count representatives whose colors occur exactly once, allowing the
map to take values outside the list being counted. -/
def H2 : Prop := ∀ (V : Type) (A : Finset V) (C : Finset ℕ) (c : V → ℕ),
    C ⊆ A.image c → ∃ U ⊆ A, 2*C.card ≤ A.card + U.card ∧
      ∀ u ∈ U, c u ∈ C ∧ ∀ z ∈ A, c z = c u → z = u

theorem change_vertex {V : Type} {G : SimpleGraph V} {L : V → Finset ℕ}
    {S : Finset V} {v : V} {a : ℕ} {c : V → ℕ} (ha : a ∈ L v)
    (lst : ∀ u ∈ S.erase v, c u ∈ L u)
    (edges : ∀ u ∈ S.erase v, ∀ w ∈ S.erase v, G.Adj u w → c u ≠ c w)
    (fresh : ∀ w ∈ S.erase v, G.Adj v w → c w ≠ a) :
    let d := fun u => if u = v then a else c u
    (∀ u ∈ S, d u ∈ L u) ∧ ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → d u ≠ d w := by
  constructor
  · intro u hu
    by_cases eq : u = v
    · subst u; simpa using ha
    · simpa only [if_neg eq] using lst u (mem_erase.mpr ⟨eq,hu⟩)
  · intro u hu w hw adj
    by_cases eu : u = v
    · subst u
      have ew : w ≠ v := adj.ne.symm
      simpa [ew] using (fresh w (mem_erase.mpr ⟨ew,hw⟩) adj).symm
    by_cases ew : w = v
    · subst w
      simpa [eu] using fresh u (mem_erase.mpr ⟨eu,hu⟩) adj.symm
    simpa only [if_neg eu, if_neg ew] using
      edges u (mem_erase.mpr ⟨eu,hu⟩) w (mem_erase.mpr ⟨ew,hw⟩) adj

/-- Even discarding an arbitrary vertex leaves a nonedge. -/
theorem missing_edge {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    (U : Finset V) (adj : ∀ u ∈ U, G.Adj v u)
    (size : localOmega G v + 1 ≤ U.card) (x : V) :
    ∃ u ∈ U.erase x, ∃ w ∈ U.erase x, u ≠ w ∧ ¬ G.Adj u w := by
  by_contra no
  let T := U.erase x
  have all (u : V) (hu : u ∈ T) := adj u (mem_of_mem_erase hu)
  have clique : G.IsClique (↑(insert v T) : Set V) := by
    intro u hu w hw ne
    rcases mem_insert.mp hu with rfl | ha
    · rcases mem_insert.mp hw with eq | hb
      · exact (ne eq.symm).elim
      · exact all w hb
    · rcases mem_insert.mp hw with rfl | hb
      · exact (all u ha).symm
      · exact of_not_not (fun h => no ⟨u,ha,w,hb,ne,h⟩)
  have bound : (insert v T).card ≤ localOmega G v := by
    unfold localOmega
    apply le_csSup
    · refine ⟨Fintype.card V,?_⟩
      rintro n ⟨s,_,_,rfl⟩
      exact card_le_univ s
    · exact ⟨insert v T,mem_insert_self _ _,clique,rfl⟩
  have nv : v ∉ T := fun h => (all v h).ne rfl
  rw [card_insert_of_notMem nv] at bound
  have : U.card - 1 ≤ T.card := pred_card_le_card_erase
  omega

theorem main : H1 → H2 → OMA.R_arxiv_1911_02672_R2.H2 := by
  intro exclude count V _ G _ L _ _ size
  let good (T : Finset V) (c : V → ℕ) :=
    (∀ u ∈ T, c u ∈ L u) ∧ ∀ u ∈ T, ∀ w ∈ T, G.Adj u w → c u ≠ c w
  by_contra bad
  let failures := (univ : Finset (Finset V)).filter (fun T => ¬ ∃ c, good T c)
  have full : univ ∈ failures := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨c,lst,edge⟩
    exact bad ⟨c,fun u => lst u (mem_univ _),fun u v => edge u (mem_univ _) v (mem_univ _)⟩
  obtain ⟨S,hS,minimal⟩ := exists_min_image failures Finset.card ⟨_,full⟩
  have no := (mem_filter.mp hS).2
  have ne : S.Nonempty := by
    by_contra h
    apply no
    rw [not_nonempty_iff_eq_empty.mp h]
    exact ⟨fun _ => 0, by simp [good]⟩
  have threshold (v : V) (_ : v ∈ S) :
      G.degree v + 1 + localOmega G v ≤ 2 * (L v).card := by
    have t := (div_le_iff₀ (by norm_num : (0:ℚ) < 2)).mp (Nat.ceil_le.mp (size v))
    rw [mul_comm] at t
    exact_mod_cast t
  have deleted (v : V) (hv : v ∈ S) : ∃ c, good (S.erase v) c := by
    by_contra h
    have le := minimal (S.erase v) (mem_filter.mpr ⟨mem_univ _,h⟩)
    have := card_erase_add_one hv
    omega
  let near (v : V) := S.filter (G.Adj v)
  have hit (v : V) (c : V → ℕ) (hc : good (S.erase v) c) :
      L v ⊆ (near v).image c := by
    intro a ha
    by_contra miss
    have fresh (w : V) (hw : w ∈ S.erase v) (adj : G.Adj v w) : c w ≠ a :=
      fun eq => miss (mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_of_mem_erase hw,adj⟩,eq⟩)
    exact no ⟨_,change_vertex ha hc.1 hc.2 fresh⟩
  apply exclude V G L S ne threshold deleted
  intro v hv c hc
  have cover := hit v c hc
  obtain ⟨U,sub,num,unique⟩ := count V (near v) (L v) c cover
  have deg : (near v).card ≤ G.degree v := by
    change (near v).card ≤ (G.neighborFinset v).card
    exact card_le_card fun u hu => (SimpleGraph.mem_neighborFinset G v u).mpr
      (mem_filter.mp hu).2
  have many : localOmega G v + 1 ≤ U.card := by
    have := threshold v hv
    omega
  have blocked (u : V) (hu : u ∈ U) (a : ℕ) (ha : a ∈ L u) (neq : a ≠ c u) :
      ∃ z ∈ S.erase v, G.Adj u z ∧ c z = a := by
    by_contra free
    let d := fun z => if z = u then a else c z
    have hd : good (S.erase v) d := by
      exact change_vertex ha
        (fun z hz => hc.1 z (mem_of_mem_erase hz))
        (fun z hz w hw => hc.2 z (mem_of_mem_erase hz) w (mem_of_mem_erase hw))
        (fun z hz adj eq => free ⟨z,mem_of_mem_erase hz,adj,eq⟩)
    obtain ⟨w,hw,eq⟩ := mem_image.mp (hit v d hd (unique u hu).1)
    by_cases same : w = u
    · subst w
      exact neq (by simpa [d] using eq)
    · exact same ((unique u hu).2 w hw (by simpa [d,same] using eq))
  refine ⟨cover,U,sub,many,?_,?_,?_⟩
  · intro u hu
    exact ⟨(unique u hu).1,(unique u hu).2,blocked u hu⟩
  · exact missing_edge G v U (fun u hu => (mem_filter.mp (sub hu)).2) many
  · intro u hu w hw neuw nadj list
    have diff : c w ≠ c u := fun eq => neuw ((unique u hu).2 w (sub hw) eq).symm
    obtain ⟨z,hz,adj,eq⟩ := blocked u hu (c w) list diff
    refine ⟨z,hz,?_,adj,eq⟩
    intro vz
    have same := (unique w hw).2 z (mem_filter.mpr ⟨mem_of_mem_erase hz,vz⟩) eq
    exact nadj (same ▸ adj)

end OMA.R_arxiv_1911_02672_R2_H2_R1

