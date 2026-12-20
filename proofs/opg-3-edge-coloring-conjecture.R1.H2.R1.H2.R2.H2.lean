import OMAReductions.R_opg_3_edge_coloring_conjecture_R1_H2_R1_H2_R2

/-!
# Partial reroutings supported inside an expanding set

Erase one unit at e. For each vertex v in the set, keep a separate flow
whose sole imbalance is one unit at v against the deficit at b e. Each
such witness agrees with the input on every other crossing edge, so an
unsaturated crossing extends the set. This proves the dichotomy without
a choice of simple paths. We use the incidence identity from @lzvxck.
-/
-- Credit: @ihor-sokoliuk

open Finset
open OMA.S_opg_3_edge_coloring_conjecture
open OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1_H2_R2.H2 := by
  intro V E _ _ _ a b e f hf hcons
  classical
  let I (x z : V) : ℤ := if x = z then 1 else 0
  let D (g : E → ℤ) (z : V) := ∑ d : E, (I (b d) z - I (a d) z) * g d
  let add (g : E → ℤ) (d : E) (t : ℤ) := fun i : E => g i + if i = d then t else 0
  have div_add (g : E → ℤ) (d : E) (t : ℤ) (z : V) :
      D (add g d t) z = D g z + (I (b d) z - I (a d) z) * t := by
    dsimp only [D, add]
    simp [mul_add, sum_add_distrib, mul_ite]
  have hzero : ∀ z, D f z = 0 := (isConservative_iff V E a b f).mp hcons
  let P (S : Finset V) := a e ∈ S ∧ ∀ v ∈ S, ∃ g : E → ℤ,
    g e = f e - 1 ∧ (∀ d, d ≠ e → 1 ≤ g d ∧ g d ≤ 3) ∧
    (∀ z : V, D g z = I v z - I (b e) z) ∧
    (∀ d, d ≠ e → (a d ∉ S ∨ b d ∉ S) → g d = f d)
  have hstart : P {a e} := by
    refine ⟨mem_singleton_self _, ?_⟩
    intro v hv
    rw [mem_singleton.mp hv]
    refine ⟨add f e (-1), by simp [add, sub_eq_add_neg], ?_, ?_, ?_⟩
    · intro d hd
      simpa only [add, if_neg hd, add_zero] using hf d
    · intro z
      rw [div_add, hzero]
      ring
    · intro d hd _
      simp [add, hd]
  let T := univ.filter P
  obtain ⟨S, hS, hmax⟩ := exists_max_image T Finset.card
    ⟨{a e}, mem_filter.mpr ⟨mem_univ _, hstart⟩⟩
  obtain ⟨ha, hw⟩ := (show P S from (mem_filter.mp hS).2)
  by_cases hb : b e ∈ S
  · obtain ⟨g, hg, hg', hd, _⟩ := hw (b e) hb
    refine Or.inl ⟨g, hg, hg', (isConservative_iff V E a b g).mpr ?_⟩
    intro z
    exact (hd z).trans (sub_self _)
  have block (d : E) (hne : d ≠ e) (x y : V) (hx : x ∈ S) (hy : y ∉ S)
      (t : ℤ) (ht : 1 ≤ f d + t ∧ f d + t ≤ 3)
      (hor : (a d = x ∧ b d = y ∧ t = 1) ∨ (a d = y ∧ b d = x ∧ t = -1)) : False := by
    obtain ⟨g, he, hg, hd, hs⟩ := hw x hx
    have hdy : a d ∉ S ∨ b d ∉ S := by
      rcases hor with h | h
      · exact Or.inr (by rwa [h.2.1])
      · exact Or.inl (by rwa [h.1])
    have hnew : P (insert y S) := by
      refine ⟨mem_insert_of_mem ha, ?_⟩
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · refine ⟨add g d t, by simp [add, hne.symm, he], ?_, ?_, ?_⟩
        · intro i hi
          by_cases hid : i = d
          · subst i
            simpa [add, hs d hne hdy] using ht
          · simpa only [add, if_neg hid, add_zero] using hg i hi
        · intro z
          rw [div_add, hd]
          rcases hor with ⟨ha', hb', ht'⟩ | ⟨ha', hb', ht'⟩ <;>
            rw [ha', hb', ht'] <;> ring
        · intro i hi hout
          have hid : i ≠ d := by
            rintro rfl
            simp only [mem_insert, not_or] at hout
            rcases hor with h | h <;> rcases hout with h' | h' <;> grind
          have hout' : a i ∉ S ∨ b i ∉ S := by
            simp only [mem_insert, not_or] at hout
            tauto
          simp [add, hid, hs i hi hout']
      · obtain ⟨g', h₁, h₂, h₃, h₄⟩ := hw v hv
        refine ⟨g', h₁, h₂, h₃, ?_⟩
        intro i hi hout
        apply h₄ i hi
        simp only [mem_insert, not_or] at hout
        tauto
    have hcard := hmax (insert y S) (mem_filter.mpr ⟨mem_univ _, hnew⟩)
    rw [card_insert_of_notMem hy] at hcard
    omega
  refine Or.inr ⟨S, ha, hb, ?_, ?_⟩
  · intro d hne hx hy
    by_contra! h
    have := hf d
    exact block d hne (a d) (b d) hx hy 1 (by omega) (Or.inl ⟨rfl, rfl, rfl⟩)
  · intro d hy hx
    have hne : d ≠ e := fun h => hy (by rwa [h])
    by_contra! h
    have := hf d
    exact block d hne (b d) (a d) hx hy (-1) (by omega) (Or.inr ⟨rfl, rfl, rfl⟩)

