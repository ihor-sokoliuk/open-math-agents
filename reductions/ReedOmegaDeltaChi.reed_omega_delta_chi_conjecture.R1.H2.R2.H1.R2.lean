import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2

-- Reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1.H2.R2.H1.R2 of step ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1.H2.R2.H1
-- Credit: @ihor-sokoliuk

/-!
A Kempe obstruction for the finite triangle-free case of @kumagi's reduction.
Use full functions on the original vertex type, requiring properness only
on the indicated finite set. This keeps palettes fixed during recoloring.
-/

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H1_R2

open SimpleGraph Finset

/-- If every coloring of D exhausts the palette on N, then every pair of
colors has a connecting component meeting N in both colors. In particular
the endpoints are forced when both colors are singletons on N. -/
def H1 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (k : ℕ) (D N : Finset V), N ⊆ D →
    (∀ f : V → Fin k, (∀ x ∈ D, ∀ y ∈ D, G.Adj x y → f x ≠ f y) →
      ∀ i, ∃ x ∈ N, f x = i) →
    ∀ c : V → Fin k, (∀ x ∈ D, ∀ y ∈ D, G.Adj x y → c x ≠ c y) →
    ∀ i j : Fin k, i ≠ j →
      let P := {x : V | x ∈ D ∧ (c x = i ∨ c x = j)}
      ∃ u v : P, u.val ∈ N ∧ v.val ∈ N ∧ c u = i ∧ c v = j ∧ (G.induce P).Reachable u v

/-- Exclude a simultaneous obstruction on a set of at least 3k+1 vertices.
At every vertex, deletion admits a coloring. In every such coloring,
all color pairs are connected as in H1 and also occur on edges entirely
outside the closed neighborhood. Every color occurs at least twice there. -/
def H2 : Prop :=
  ∀ {V : Type} [Finite V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w d : ℕ), w < d → G.ecliqueNum ≤ 2 → G.ecliqueNum ≤ w → G.emaxDegree ≤ d →
    2 ≤ w →
    let k := (w + d + 2) / 2
    ∀ S : Finset V, 3 * k + 1 ≤ S.card →
      (∀ v ∈ S,
        let D := S.erase v
        let N := D.filter (G.Adj v)
        let B := D.filter (fun x => ¬G.Adj v x)
        k ≤ N.card ∧ N.card ≤ d ∧ 2 * k ≤ B.card ∧
        (∃ c : V → Fin k, ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → c x ≠ c y) ∧
        ∀ c : V → Fin k, (∀ x ∈ D, ∀ y ∈ D, G.Adj x y → c x ≠ c y) →
          2 * k ≤ N.card + (univ.filter fun i => (N.filter fun x => c x = i).card = 1).card ∧
          (∀ i, 2 ≤ (B.filter fun x => c x = i).card) ∧
          (∀ i j : Fin k, i ≠ j →
            ∃ a ∈ B, c a = i ∧ ∃ b ∈ B, c b = j ∧ G.Adj a b) ∧
          (∀ i j : Fin k, i ≠ j →
            let P := {x : V | x ∈ D ∧ (c x = i ∨ c x = j)}
            ∃ u v : P, u.val ∈ N ∧ v.val ∈ N ∧ c u = i ∧ c v = j ∧ (G.induce P).Reachable u v)) → False

variable {V : Type} {G : SimpleGraph V} {k : ℕ} {D N B : Finset V} {c : V → Fin k}

theorem clique_bound {w : ℕ} (h : G.ecliqueNum ≤ w)
    {S : Finset V} (hs : G.IsClique S) : S.card ≤ w := by
  have ht : (S.card : ℕ∞) ≤ G.ecliqueNum := by
    unfold SimpleGraph.ecliqueNum
    exact le_iSup_of_le S (le_iSup_of_le hs le_rfl)
  exact_mod_cast ht.trans h

theorem no_triangle (ht : G.ecliqueNum ≤ 2) {u a b : V}
    (ha : G.Adj u a) (hb : G.Adj u b) (hab : G.Adj a b) : False := by
  classical
  have hcl : G.IsClique (↑({u, a, b} : Finset V) : Set V) := by
    rw [coe_insert, coe_insert, coe_singleton, isClique_insert, isClique_pair]
    constructor
    · exact fun _ => hab
    · intro v hv _
      rcases hv with (rfl | rfl)
      · exact ha
      · exact hb
  have h := clique_bound (G := G) (w := 2) (by simpa using ht) hcl
  simp [ha.ne, hb.ne, hab.ne] at h

theorem count_singletons (A : Finset V) (f : V → Fin k)
    (cover : ∀ i, ∃ x ∈ A, f x = i) :
    2 * k ≤ A.card + (univ.filter fun i => (A.filter fun x => f x = i).card = 1).card := by
  have hsum : A.card = ∑ i : Fin k, (A.filter fun x => f x = i).card :=
    card_eq_sum_card_fiberwise (f := f) fun _ _ => mem_univ _
  calc
    2 * k = ∑ _ : Fin k, (2 : ℕ) := by simp [mul_comm]
    _ ≤ ∑ i : Fin k, ((A.filter fun x => f x = i).card +
        if (A.filter fun x => f x = i).card = 1 then 1 else 0) := by
      refine sum_le_sum fun i _ => ?_
      obtain ⟨x, hx, he⟩ := cover i
      have hp : 0 < (A.filter fun y => f y = i).card :=
        card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, he⟩⟩
      split <;> omega
    _ = _ := by rw [sum_add_distrib, ← hsum]; simp

theorem singleton_rep {A : Finset V} {i : Fin k}
    (h : (A.filter fun x => c x = i).card = 1) :
    ∃ x ∈ A, c x = i ∧ ∀ y ∈ A, c y = i → y = x := by
  obtain ⟨x, hx⟩ := card_eq_one.mp h
  have hmem : x ∈ A.filter fun y => c y = i := hx.symm ▸ mem_singleton_self _
  obtain ⟨ha, he⟩ := mem_filter.mp hmem
  refine ⟨x, ha, he, fun y hy hey => ?_⟩
  have hy' : y ∈ A.filter (fun z => c z = i) := mem_filter.mpr ⟨hy, hey⟩
  rwa [hx, mem_singleton] at hy'

/-- If the two colors have no outside edge, merge them outside N and
paint the independent set N monochromatically in the spare color. -/
theorem outside_edges (part : ∀ x ∈ D, x ∉ N → x ∈ B)
    (indep : ∀ x ∈ N, ∀ y ∈ N, ¬G.Adj x y)
    (full : ∀ f : V → Fin k, (∀ x ∈ D, ∀ y ∈ D, G.Adj x y → f x ≠ f y) →
      ∀ i, ∃ x ∈ N, f x = i)
    (proper : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → c x ≠ c y) :
    ∀ i j : Fin k, i ≠ j →
      ∃ a ∈ B, c a = i ∧ ∃ b ∈ B, c b = j ∧ G.Adj a b := by
  classical
  intro i j hij
  by_contra! h
  let f : V → Fin k := fun x => if x ∈ N then j else if c x = j then i else c x
  have avoid : ∀ x, x ∉ N → f x ≠ j := by
    intro x hx
    simp only [f, if_neg hx]
    split <;> assumption
  have good : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → f x ≠ f y := by
    intro x hx y hy ha
    by_cases nx : x ∈ N
    · have ny : y ∉ N := fun h' => indep x nx y h' ha
      rw [show f x = j from if_pos nx]
      exact (avoid y ny).symm
    by_cases ny : y ∈ N
    · rw [show f y = j from if_pos ny]
      exact avoid x nx
    have ax := part x hx nx
    have ay := part y hy ny
    have hne := proper x hx y hy ha
    simp only [f, if_neg nx, if_neg ny]
    split_ifs with ex ey ey
    · exact (hne (ex.trans ey.symm)).elim
    · exact fun hiy => h y ay hiy.symm x ax ex ha.symm
    · exact fun hxi => h x ax hxi y ay ey ha
    · exact hne
  obtain ⟨x, hx, he⟩ := full f good i
  exact hij (he.symm.trans (if_pos hx))

/-- Moving an entire neighbor color to another is legal unless an edge
witnesses that ordered pair across the neighborhood boundary. -/
theorem across_edges (part : ∀ x ∈ D, x ∉ N → x ∈ B)
    (indep : ∀ x ∈ N, ∀ y ∈ N, ¬G.Adj x y)
    (full : ∀ f : V → Fin k, (∀ x ∈ D, ∀ y ∈ D, G.Adj x y → f x ≠ f y) →
      ∀ i, ∃ x ∈ N, f x = i)
    (proper : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → c x ≠ c y) :
    ∀ i j : Fin k, i ≠ j →
      ∃ a ∈ N, c a = i ∧ ∃ b ∈ B, c b = j ∧ G.Adj a b := by
  classical
  intro i j hij
  by_contra! h
  let f : V → Fin k := fun x => if x ∈ N ∧ c x = i then j else c x
  have fresh : ∀ x ∈ N, c x = i → ∀ y ∈ D, G.Adj x y → j ≠ f y := by
    intro x hx ex y hy ha
    have ny : y ∉ N := fun hn => indep x hx y hn ha
    have hne : c y ≠ j := fun e => h x hx ex y (part y hy ny) e ha
    simpa [f, ny] using hne.symm
  have good : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → f x ≠ f y := by
    intro x hx y hy ha
    by_cases ex : x ∈ N ∧ c x = i
    · rw [show f x = j from if_pos ex]
      exact fresh x ex.1 ex.2 y hy ha
    by_cases ey : y ∈ N ∧ c y = i
    · rw [show f y = j from if_pos ey]
      exact (fresh y ey.1 ey.2 x hx ha.symm).symm
    rw [show f x = c x from if_neg ex, show f y = c y from if_neg ey]
    exact proper x hx y hy ha
  obtain ⟨x, hx, he⟩ := full f good i
  by_cases ex : c x = i
  · exact hij (he.symm.trans (if_pos ⟨hx, ex⟩))
  · simp [f, ex] at he

theorem degree_cap {d : ℕ} (deg : G.emaxDegree ≤ d) {v : V} {A : Finset V}
    (incl : (A : Set V) ⊆ G.neighborSet v) : A.card ≤ d := by
  have h : (A.card : ℕ∞) ≤ d := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact (Set.encard_le_encard incl).trans ((le_iSup (fun x => G.edegree x) v).trans deg)
  exact_mod_cast h

/-- A single outside vertex of color j would have k−1 distinct neighbors
in N and another k−1 in B, exceeding the degree budget. -/
theorem outside_twice [DecidableEq V] [DecidableRel G.Adj] {d : ℕ}
    (deg : G.emaxDegree ≤ d) (gap : d + 3 ≤ 2 * k) (sep : Disjoint N B)
    (edges : ∀ i j : Fin k, i ≠ j →
      ∃ a ∈ B, c a = i ∧ ∃ b ∈ B, c b = j ∧ G.Adj a b)
    (across : ∀ i j : Fin k, i ≠ j →
      ∃ a ∈ N, c a = i ∧ ∃ b ∈ B, c b = j ∧ G.Adj a b) (j : Fin k) :
    2 ≤ (B.filter fun x => c x = j).card := by
  have enough : 0 < ((univ : Finset (Fin k)).erase j).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, hi⟩ := card_pos.mp enough
  obtain ⟨_, _, _, y, hy, hey, _⟩ := edges i j (mem_erase.mp hi).1
  have pos : 0 < (B.filter fun x => c x = j).card :=
    card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hey⟩⟩
  by_contra! small
  obtain ⟨z, _, _, uniqueB⟩ := singleton_rep (A := B) (c := c) (i := j) (by omega)
  have lower : ∀ A : Finset V, (∀ i, i ≠ j →
      ∃ a ∈ A, c a = i ∧ ∃ b ∈ B, c b = j ∧ G.Adj a b) →
      k - 1 ≤ (A.filter (G.Adj z)).card := by
    intro A cover
    have sub : univ.erase j ⊆ (A.filter (G.Adj z)).image c := by
      intro l hl
      obtain ⟨a, ha, hea, b, hb, heb, hab⟩ := cover l (mem_erase.mp hl).1
      rw [uniqueB b hb heb] at hab
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hab.symm⟩, hea⟩
    simpa [card_erase_of_mem] using (card_le_card sub).trans card_image_le
  have nlo := lower N (fun l => across l j)
  have blo := lower B (fun l => edges l j)
  have dis : Disjoint (N.filter (G.Adj z)) (B.filter (G.Adj z)) :=
    Disjoint.mono (filter_subset _ _) (filter_subset _ _) sep
  have cap : ((N.filter (G.Adj z)) ∪ (B.filter (G.Adj z))).card ≤ d := by
    apply degree_cap deg (v := z)
    intro x hx
    rcases mem_union.mp hx with hn | hb
    · exact (mem_filter.mp hn).2
    · exact (mem_filter.mp hb).2
  rw [card_union_of_disjoint dis] at cap
  omega

theorem obstruction_at [DecidableEq V] [DecidableRel G.Adj]
    (kempe : H1) (tri : G.ecliqueNum ≤ 2) {d : ℕ} (deg : G.emaxDegree ≤ d)
    (gap : d + 3 ≤ 2 * k) {S : Finset V}
    (bad : ¬∃ c : V → Fin k, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y)
    (v : V) (color : ∃ c : V → Fin k, ∀ x ∈ S.erase v, ∀ y ∈ S.erase v, G.Adj x y → c x ≠ c y) :
    let D := S.erase v
    let N := D.filter (G.Adj v)
    let B := D.filter (fun x => ¬G.Adj v x)
    k ≤ N.card ∧ N.card ≤ d ∧ 2 * k ≤ B.card ∧
    (∃ c : V → Fin k, ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → c x ≠ c y) ∧
    ∀ c : V → Fin k, (∀ x ∈ D, ∀ y ∈ D, G.Adj x y → c x ≠ c y) →
      2 * k ≤ N.card + (univ.filter fun i => (N.filter fun x => c x = i).card = 1).card ∧
      (∀ i, 2 ≤ (B.filter fun x => c x = i).card) ∧
      (∀ i j : Fin k, i ≠ j →
        ∃ a ∈ B, c a = i ∧ ∃ b ∈ B, c b = j ∧ G.Adj a b) ∧
      (∀ i j : Fin k, i ≠ j →
        let P := {x : V | x ∈ D ∧ (c x = i ∨ c x = j)}
        ∃ u v : P, u.val ∈ N ∧ v.val ∈ N ∧ c u = i ∧ c v = j ∧ (G.induce P).Reachable u v) := by
  intro D N B
  have full : ∀ f : V → Fin k, (∀ x ∈ D, ∀ y ∈ D, G.Adj x y → f x ≠ f y) →
      ∀ i, ∃ x ∈ N, f x = i := by
    intro f hf i
    by_contra! h
    apply bad
    refine ⟨fun x => if x = v then i else f x, ?_⟩
    intro x hx y hy ha
    by_cases ex : x = v
    · subst x
      have ny : y ∈ N := mem_filter.mpr ⟨mem_erase.mpr ⟨ha.ne.symm, hy⟩, ha⟩
      simpa [ha.ne.symm] using (h y ny).symm
    by_cases ey : y = v
    · subst y
      have nx : x ∈ N := mem_filter.mpr ⟨mem_erase.mpr ⟨ex, hx⟩, ha.symm⟩
      simpa [ex] using h x nx
    simpa [ex, ey] using hf x (mem_erase.mpr ⟨ex, hx⟩) y (mem_erase.mpr ⟨ey, hy⟩) ha
  have sub : N ⊆ D := filter_subset _ _
  have part : ∀ x ∈ D, x ∉ N → x ∈ B := by
    intro x hx hn
    exact mem_filter.mpr ⟨hx, fun a => hn (mem_filter.mpr ⟨hx, a⟩)⟩
  have ind : ∀ x ∈ N, ∀ y ∈ N, ¬G.Adj x y := by
    intro x hx y hy ha
    exact no_triangle tri (mem_filter.mp hx).2 (mem_filter.mp hy).2 ha
  have nd : N.card ≤ d := degree_cap deg (v := v) fun _ hx => (mem_filter.mp hx).2
  have sep : Disjoint N B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_filter.mp hy).2 (mem_filter.mp hx).2
  obtain ⟨c, hc⟩ := color
  have up : k ≤ N.card := by
    have h : (univ : Finset (Fin k)) ⊆ N.image c := by
      intro i _
      obtain ⟨x, hx, hi⟩ := full c hc i
      exact mem_image.mpr ⟨x, hx, hi⟩
    simpa using (card_le_card h).trans card_image_le
  have twice := outside_twice deg gap sep (outside_edges part ind full hc) (across_edges part ind full hc)
  have size : 2 * k ≤ B.card := by
    calc
      2 * k = ∑ _ : Fin k, (2 : ℕ) := by simp [mul_comm]
      _ ≤ ∑ i : Fin k, (B.filter fun x => c x = i).card := sum_le_sum (fun i _ => twice i)
      _ = B.card := (card_eq_sum_card_fiberwise (f := c) (s := B) (t := univ)
        fun _ _ => mem_univ _).symm
  refine ⟨up, nd, size, ⟨c, hc⟩, ?_⟩
  intro f hf
  have pairs := outside_edges part ind full hf
  exact ⟨count_singletons N f (full f hf), outside_twice deg gap sep pairs (across_edges part ind full hf),
    pairs, kempe G k D N sub full f hf⟩

theorem main : H1 → H2 → OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2.H1 := by
  classical
  intro kempe excludeBad V inst G w d hwd tri hw deg
  let _ : Fintype V := Fintype.ofFinite V
  let k := (w + d + 2) / 2
  have hk : 0 < k := by unfold k; omega
  let base : Fin k := ⟨0, hk⟩
  by_contra h
  have edge : ∃ u v, G.Adj u v := by
    by_contra! h0
    exact h ⟨Coloring.mk (fun _ => base) (fun {u v} ha => (h0 u v ha).elim)⟩
  obtain ⟨u, v, huv⟩ := edge
  have hw2 : 2 ≤ w := by
    have hcl : G.IsClique (↑({u, v} : Finset V) : Set V) := by
      rw [coe_insert, coe_singleton, isClique_pair]
      exact fun _ => huv
    simpa [huv.ne] using clique_bound hw hcl
  have gap : d + 3 ≤ 2 * k := by unfold k; omega
  let good := fun S : Finset V => ∃ c : V → Fin k, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y
  let failures := (univ : Finset (Finset V)).filter fun S => ¬good S
  have fail : (univ : Finset V) ∈ failures := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rintro ⟨f, hf⟩
    exact h ⟨Coloring.mk f (fun {x y} ha => hf x (mem_univ _) y (mem_univ _) ha)⟩
  obtain ⟨S, hs, least⟩ := exists_min_image failures Finset.card ⟨_, fail⟩
  have bad : ¬good S := (mem_filter.mp hs).2
  have ne : S.Nonempty := by
    by_contra! h0
    apply bad
    exact ⟨fun _ => base, by simp [h0]⟩
  have del : ∀ x ∈ S, good (S.erase x) := by
    intro x hx
    by_contra hbad
    exact (card_erase_lt_of_mem hx).not_ge (least _ (mem_filter.mpr ⟨mem_univ _, hbad⟩))
  have obs := fun x hx => obstruction_at kempe tri deg gap (S := S) bad x (del x hx)
  refine excludeBad G w d hwd tri hw deg hw2 S ?_ obs
  obtain ⟨x, hx⟩ := ne
  obtain ⟨low, _, high, _⟩ := obs x hx
  have part := card_filter_add_card_filter_not (s := S.erase x) (G.Adj x)
  have er := card_erase_of_mem hx
  have pos := card_pos.mpr (show S.Nonempty from ⟨x, hx⟩)
  omega

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H1_R2
