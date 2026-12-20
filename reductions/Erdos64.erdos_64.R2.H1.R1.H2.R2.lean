import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1

/-!
Credit: @ihor-sokoliuk. Grow a deletion order from a prescribed root using
the cubic-closed cut assumption. The earlier neighbors of each vertex form
a set of prospective endpoints. Distinct vertices give disjoint sets of
ordered pairs, and each pair already has a path using only earlier vertices.
At each high vertex the strict prefix is closed under cubic neighbors.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H2_R2

open SimpleGraph Finset

/-- The ordered path problem. The root is the only vertex that can have
more than two later neighbors. Each marked pair already admits an earlier
path. Can one of these paths be chosen two edges short of a power of two? -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : Fin n → ℕ) (root : Fin n),
    let P := fun v => (G.neighborFinset v).filter (fun u => r u < r v)
    let pairs := univ.biUnion (fun v => (P v).offDiag)
    3 ≤ G.minDegree → (∃ v, 4 ≤ G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    ¬ cycleGraph 8 ⊑ G →
    Function.Injective r → r root = 0 → (∀ v, r v < n) →
    (∀ v, v ≠ root → (P v).Nonempty ∧ G.degree v ≤ (P v).card + 2 ∧
      (4 ≤ G.degree v → ∀ a, r a < r v → ∀ b, G.Adj a b → G.degree b = 3 → r b < r v)) →
    n + (univ.filter (fun v => 4 ≤ G.degree v)).card + 4 ≤ pairs.card →
    (∀ v a b, (a,b) ∈ (P v).offDiag →
      ¬ G.Adj a b ∧ (∀ w, G.Adj w a → G.Adj w b → w = v) ∧
      ∃ p : G.Walk a b, p.IsPath ∧ ∀ w ∈ p.support, r w < r v) →
    ∃ (v a b : Fin n) (k : ℕ) (p : G.Walk a b),
      (a,b) ∈ (P v).offDiag ∧ 2 ≤ k ∧ p.IsPath ∧
      (∀ w ∈ p.support, r w < r v) ∧ p.length + 2 = 2^k

/-- An extremal count that works for every order, without the cut assumption. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n → ℕ),
    0 < n → 3 ≤ G.minDegree → Function.Injective r →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    let P := fun v => (G.neighborFinset v).filter (fun u => r u < r v)
    n + (univ.filter (fun v => 4 ≤ G.degree v)).card + 4 ≤
      (univ.biUnion (fun v => (P v).offDiag)).card

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma next_vertex
    (cut : ∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card)
    (C : Finset (Fin n)) (hc : C.Nonempty) (ho : ∃ x, x ∉ C) :
    ∃ v ∉ C, G.degree v ≤ ((G.neighborFinset v) ∩ C).card + 2 ∧
      (4 ≤ G.degree v → ∀ a ∈ C, ∀ b, G.Adj a b → G.degree b = 3 → b ∈ C) := by
  by_cases h : ∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C
  · obtain ⟨v, hv, _, high⟩ := cut C hc ho h
    exact ⟨v, hv, by omega, fun _ _ ha _ e hd => h ha e hd⟩
  · push Not at h
    obtain ⟨a, b, ha, adj, deg, hb⟩ := h
    have pos : 0 < ((G.neighborFinset b) ∩ C).card :=
      card_pos.mpr ⟨a, mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr adj.symm, ha⟩⟩
    exact ⟨b, hb, by omega, fun large => by omega⟩

/-- Any nonempty proper induced subgraph has a vertex of internal degree at most two. -/
lemma internal
    (peel : ∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      ∃ v ∉ C, G.degree v ≤ ((G.neighborFinset v) ∩ C).card + 2)
    (S : Finset (Fin n)) (hs : S.Nonempty) (hm : ∃ x, x ∉ S) :
    ∃ v ∈ S, ((G.neighborFinset v) ∩ S).card ≤ 2 := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := hm
  obtain ⟨v, hv, deg⟩ := peel Sᶜ ⟨b, mem_compl.mpr hb⟩ ⟨a, by simp [ha]⟩
  have split := card_sdiff_add_card_inter (G.neighborFinset v) S
  rw [card_neighborFinset_eq_degree] at split
  rw [← sdiff_eq_inter_compl] at deg
  exact ⟨v, by simpa using hv, by omega⟩

lemma deletion_order
    (peel : ∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      ∃ v ∉ C, G.degree v ≤ ((G.neighborFinset v) ∩ C).card + 2 ∧
        (4 ≤ G.degree v → ∀ a ∈ C, ∀ b, G.Adj a b → G.degree b = 3 → b ∈ C))
    (root : Fin n) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧ r root = 0 ∧ (∀ v, r v < n) ∧
      ∀ v, v ≠ root →
        G.degree v ≤ ((G.neighborFinset v).filter (fun u => r u < r v)).card + 2 ∧
          (4 ≤ G.degree v → ∀ a, r a < r v → ∀ b, G.Adj a b → G.degree b = 3 → r b < r v) := by
  suffices extend : ∀ k : ℕ, ∀ (C : Finset (Fin n)) (f : Fin n → ℕ),
      n ≤ C.card + k → root ∈ C → f root = 0 →
      (∀ x ∈ C, f x < C.card) →
      (∀ x ∈ C, ∀ y ∈ C, f x = f y → x = y) →
      (∀ v ∈ C, v ≠ root →
        G.degree v ≤ ((G.neighborFinset v).filter (fun u => f u < f v ∧ u ∈ C)).card + 2 ∧
        (4 ≤ G.degree v → ∀ a ∈ C, f a < f v →
          ∀ b, G.Adj a b → G.degree b = 3 → b ∈ C ∧ f b < f v)) →
      ∃ r : Fin n → ℕ, Function.Injective r ∧ r root = 0 ∧ (∀ v, r v < n) ∧
        ∀ v, v ≠ root →
          G.degree v ≤ ((G.neighborFinset v).filter (fun u => r u < r v)).card + 2 ∧
            (4 ≤ G.degree v → ∀ a, r a < r v → ∀ b, G.Adj a b → G.degree b = 3 → r b < r v) by
    exact extend n {root} (fun _ => 0) (by simp) (by simp) rfl
      (by simp) (by simp) (by simp)
  intro k
  induction k with
  | zero =>
    intro C f size _ zero bound inj before
    have eq : C = univ := eq_univ_of_card C (by simpa using
        (Nat.le_antisymm (card_le_univ C) (by simpa using size)))
    subst C
    refine ⟨f, fun {x y} h => inj _ (mem_univ x) _ (mem_univ y) h, zero, ?_, ?_⟩
    · simpa using bound
    · simpa using before
  | succ k ih =>
    intro C f size rootC zero bound inj before
    by_cases small : n ≤ C.card + k
    · exact ih C f small rootC zero bound inj before
    have out : ∃ x, x ∉ C := by
      by_contra! full
      have eq : C = univ := eq_univ_of_forall full
      rw [eq, card_univ, Fintype.card_fin] at small
      omega
    obtain ⟨v, hv, low, closed⟩ := peel C ⟨root, rootC⟩ out
    let g := fun x => if x = v then C.card else f x
    have old (x : Fin n) (hx : x ∈ C) : g x = f x := by
      have ne : x ≠ v := by rintro rfl; contradiction
      simp [g, ne]
    have new : g v = C.card := by simp [g]
    apply ih (insert v C) g (by rw [card_insert_of_notMem hv]; omega)
      (mem_insert_of_mem rootC) ((old _ rootC).trans zero)
    · intro x hx
      rw [card_insert_of_notMem hv]
      rcases mem_insert.mp hx with rfl|hx
      · omega
      · rw [old x hx]
        exact Nat.lt_succ_of_lt (bound _ hx)
    · intro x xmem y ymem h
      rcases mem_insert.mp xmem with rfl|hx <;> rcases mem_insert.mp ymem with rfl|hy
      · rfl
      · rw [old y hy] at h
        have := bound y hy
        omega
      · rw [old x hx] at h
        have := bound x hx
        omega
      · rw [old x hx, old y hy] at h
        exact inj x hx y hy h
    · intro z hz ne
      rcases mem_insert.mp hz with rfl|hz
      · refine ⟨low.trans (Nat.add_le_add_right (card_le_card ?_) _), ?_⟩
        swap
        · intro high a ha smallA b e deg
          have prevA : a ∈ C := (mem_insert.mp ha).resolve_left (by rintro rfl; omega)
          have prevB := closed high a prevA b e deg
          exact ⟨mem_insert_of_mem prevB, by rw [old _ prevB, new]; exact bound _ prevB⟩
        intro x hx
        obtain ⟨adj, mem⟩ := mem_inter.mp hx
        exact mem_filter.mpr ⟨adj, by rw [old _ mem, new]; exact bound _ mem, mem_insert_of_mem mem⟩
      · refine ⟨(before z hz ne).1.trans (Nat.add_le_add_right (card_le_card ?_) _), ?_⟩
        swap
        · intro high a ha smallA b e deg
          have prevA : a ∈ C := (mem_insert.mp ha).resolve_left (by
            intro h
            rw [h, new, old _ hz] at smallA
            have := bound z hz
            omega)
          rw [old _ prevA, old _ hz] at smallA
          obtain ⟨prevB, fB⟩ := (before z hz ne).2 high a prevA smallA b e deg
          exact ⟨mem_insert_of_mem prevB, by rw [old _ prevB, old _ hz]; exact fB⟩
        intro x hx
        obtain ⟨adj, lt, mem⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨adj, by rw [old _ mem, old _ hz]; exact lt, mem_insert_of_mem mem⟩


lemma to_root (r : Fin n → ℕ) (root : Fin n)
    (early : ∀ v, v ≠ root →
      ((G.neighborFinset v).filter (fun u => r u < r v)).Nonempty)
    (a : Fin n) : ∃ p : G.Walk a root, ∀ w ∈ p.support, r w ≤ r a := by
  suffices aux : ∀ k a, r a ≤ k → ∃ p : G.Walk a root, ∀ w ∈ p.support, r w ≤ r a from
    aux (r a) a le_rfl
  intro k
  induction k with
  | zero =>
    intro v hv
    by_cases eq : v = root
    · subst v
      exact ⟨.nil, by simp⟩
    obtain ⟨u, hu⟩ := early v eq
    have := (mem_filter.mp hu).2
    omega
  | succ k ih =>
    intro v hv
    by_cases eq : v = root
    · subst v
      exact ⟨.nil, by simp⟩
    obtain ⟨u, hu⟩ := early v eq
    obtain ⟨e, lt⟩ := mem_filter.mp hu
    obtain ⟨p, hp⟩ := ih u (by omega)
    refine ⟨.cons ((G.mem_neighborFinset v u).mp e) p, ?_⟩
    intro w hw
    rw [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl|hw
    · exact le_rfl
    · exact (hp w hw).trans lt.le

lemma prefix_path (r : Fin n → ℕ) (root : Fin n)
    (early : ∀ v, v ≠ root →
      ((G.neighborFinset v).filter (fun u => r u < r v)).Nonempty)
    (a b v : Fin n) (ha : r a < r v) (hb : r b < r v) :
    ∃ p : G.Walk a b, p.IsPath ∧ ∀ w ∈ p.support, r w < r v := by
  obtain ⟨p, hp⟩ := to_root G r root early a
  obtain ⟨q, hq⟩ := to_root G r root early b
  let t := p.append q.reverse
  refine ⟨t.bypass, t.bypass_isPath, ?_⟩
  intro w hw
  have hm := t.support_bypass_subset_support hw
  rcases (p.mem_support_append_iff q.reverse).mp hm with h|h
  · exact (hp _ h).trans_lt ha
  · rw [Walk.support_reverse, List.mem_reverse] at h
    exact (hq _ h).trans_lt hb

omit [DecidableRel G.Adj] in
lemma close (r : Fin n → ℕ) (v a b : Fin n) (k : ℕ) (p : G.Walk a b)
    (ha : G.Adj v a) (hb : G.Adj v b) (hk : 2 ≤ k) (hp : p.IsPath)
    (earlier : ∀ w ∈ p.support, r w < r v) (len : p.length + 2 = 2^k) :
    ∃ c : G.Walk v v, c.IsCycle ∧ c.length = 2^k := by
  have avoid : v ∉ p.support := fun h => (lt_irrefl _ (earlier v h))
  have hh : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  let c := Walk.cons ha (p.concat hb.symm)
  have cl : c.length = 2^k := by
    simp only [c, Walk.length_cons, Walk.length_concat]
    omega
  refine ⟨c, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by omega⟩, cl⟩
  simp only [c, Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_copy]
  exact hp.concat avoid hb.symm

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1.H2 := by
  intro path count n G inst _ deg high independent _ tri codeg eight _ _ cut _ _ _ large
  obtain ⟨root, hhigh⟩ := high
  obtain ⟨r, inj, hr, bound, order⟩ := deletion_order G (next_vertex G cut) root
  let P := fun v => (G.neighborFinset v).filter (fun u => r u < r v)
  have early : ∀ v, v ≠ root → (P v).Nonempty := by
    intro v ne
    have lower := deg.trans (G.minDegree_le_degree v)
    have upper : G.degree v ≤ (P v).card + 2 := (order v ne).1
    exact card_pos.mp (by omega)
  have mark : ∀ v a b, (a,b) ∈ (P v).offDiag →
      ¬ G.Adj a b ∧ (∀ w, G.Adj w a → G.Adj w b → w = v) ∧
      ∃ p : G.Walk a b, p.IsPath ∧ ∀ w ∈ p.support, r w < r v := by
    intro v a b h
    obtain ⟨ha, hb, ne⟩ := mem_offDiag.mp h
    obtain ⟨ea, la⟩ := mem_filter.mp ha
    obtain ⟨eb, lb⟩ := mem_filter.mp hb
    have xa := (G.mem_neighborFinset v a).mp ea
    have xb := (G.mem_neighborFinset v b).mp eb
    refine ⟨tri _ _ _ xb.symm xa, ?_, prefix_path G r root early a b v la lb⟩
    intro w wa wb
    exact card_le_one.mp (codeg a b ne) w
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr wa.symm, (G.mem_neighborFinset _ _).mpr wb.symm⟩)
      v (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xa.symm, (G.mem_neighborFinset _ _).mpr xb.symm⟩)
  obtain ⟨v, a, b, k, p, mem, hk, hp, supp, len⟩ :=
    path n G r root deg ⟨root, hhigh⟩ independent eight inj hr bound
      (fun v hv => ⟨early v hv, order v hv⟩) (count n G r (by omega) deg inj codeg) mark
  obtain ⟨ha, hb, _⟩ := mem_offDiag.mp mem
  obtain ⟨c, cyc, size⟩ := close G r v a b k p
    ((G.mem_neighborFinset _ _).mp (mem_filter.mp ha).1)
    ((G.mem_neighborFinset _ _).mp (mem_filter.mp hb).1) hk hp supp len
  exact ⟨k, v, c, hk, cyc, size⟩

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H2_R2
