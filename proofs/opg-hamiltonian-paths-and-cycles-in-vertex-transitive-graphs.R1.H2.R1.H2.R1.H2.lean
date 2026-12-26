import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R1_H2_R1

/-!
# The endpoint obstruction from rotations of a longest path

Credit: @ihor-sokoliuk
-/

open Finset
open scoped Classical

namespace PathDegree

variable {V : Type} {G : SimpleGraph V}

-- Credit: @sbkoth for the list, maximality and cycle lemmas through cycle_length_eq_card.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/reductions/opg-hamiltonian-paths-and-cycles-in-vertex-transitive-graphs.R1.H2.R5.lean
/-- Convert a nonempty list of adjacent vertices into a walk whose support is that list. -/
lemma walkOfChain : ∀ (l : List V) (h : l ≠ []) (_ : l.IsChain G.Adj),
    ∃ p : G.Walk (l.head h) (l.getLast h), p.support = l
  | [_], _, _ => ⟨SimpleGraph.Walk.nil, rfl⟩
  | x :: y :: rest, _, hc =>
    have hxy : G.Adj x y := (List.isChain_cons_cons.mp hc).1
    have hrest : (y :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hc).2
    by
      obtain ⟨p, hp⟩ := walkOfChain (y :: rest) (List.cons_ne_nil y rest) hrest
      exact ⟨SimpleGraph.Walk.cons hxy p, congrArg (x :: ·) hp⟩

/-- A Hamiltonian path follows from a duplicate-free adjacent list of length `Fintype.card V`. -/
lemma hamiltonian_of_list [Fintype V] [DecidableEq V] (l : List V) (hne : l ≠ []) (hc : l.IsChain G.Adj)
    (hnd : l.Nodup) (hlen : l.length = Fintype.card V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  obtain ⟨p, hp⟩ := walkOfChain l hne hc
  have hmem : ∀ a : V, a ∈ l := by
    have huniv : l.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hnd, hlen]
    intro a
    exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ a)
  refine ⟨l.head hne, l.getLast hne, p, fun a => ?_⟩
  rw [hp]
  exact le_antisymm (List.nodup_iff_count_le_one.mp hnd a) (List.count_pos_iff.mpr (hmem a))

/-- Helper: `IsChain G.Adj` is preserved by reversing a list (since `G.Adj` is symmetric). -/
lemma isChain_reverse {l : List V} (hc : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact hc.imp (fun _ _ h => h.symm)

/-- Helper: `IsChain G.Adj` for appending two nonempty chains linked at their boundary. -/
lemma isChain_append {a b : List V} (ha : a ≠ []) (hb : b ≠ [])
    (hca : a.IsChain G.Adj) (hcb : b.IsChain G.Adj) (hlink : G.Adj (a.getLast ha) (b.head hb)) :
    (a ++ b).IsChain G.Adj := by
  rw [List.isChain_append]
  refine ⟨hca, hcb, fun x hx y hy => ?_⟩
  rw [List.getLast?_eq_some_getLast ha, Option.mem_some_iff] at hx
  rw [List.head?_eq_some_head hb, Option.mem_some_iff] at hy
  rwa [← hx, ← hy]

/-- Helper: `l.take m` is a chain if `l` is. -/
lemma isChain_take {l : List V} (hc : l.IsChain G.Adj) (m : ℕ) :
    (l.take m).IsChain G.Adj :=
  hc.take m

/-- Helper: `l.drop m` is a chain if `l` is. -/
lemma isChain_drop {l : List V} (hc : l.IsChain G.Adj) (m : ℕ) :
    (l.drop m).IsChain G.Adj :=
  hc.drop m

/-- Exists a simple path of maximum length. -/
lemma exists_longest_path [Fintype V] (hne_v : Nonempty V) :
    ∃ l : List V, l ≠ [] ∧ l.IsChain G.Adj ∧ l.Nodup ∧
      ∀ l' : List V, l'.IsChain G.Adj → l'.Nodup → l'.length ≤ l.length := by
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun m =>
    ∃ l : List V, l.length = m ∧ l.IsChain G.Adj ∧ l.Nodup
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hne_v
  obtain ⟨v₀⟩ := hne_v
  have h1 : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    exact ⟨[v₀], rfl, List.isChain_singleton v₀, List.nodup_singleton v₀⟩
  let M := S.max' ⟨1, h1⟩
  have hM : M ∈ S := Finset.max'_mem S ⟨1, h1⟩
  have hMge : 1 ≤ M := Finset.le_max' S 1 h1
  obtain ⟨l, hlen, hc, hnd⟩ := (Finset.mem_filter.mp hM).2
  have hne : l ≠ [] := fun e => by simp [e] at hlen; omega
  refine ⟨l, hne, hc, hnd, fun l' hc' hnd' => ?_⟩
  have hle : l'.length ≤ Fintype.card V := hnd'.length_le_card
  have hmem : l'.length ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), ⟨l', rfl, hc', hnd'⟩⟩
  rw [hlen]
  exact Finset.le_max' S l'.length hmem

/-- Every neighbor of an endpoint of a longest simple path lies on the path. -/
lemma adj_head_mem_of_longest [DecidableEq V] {l : List V} (hne : l ≠ [])
    (hc : l.IsChain G.Adj) (hnd : l.Nodup)
    (hmax : ∀ l' : List V, l'.IsChain G.Adj → l'.Nodup → l'.length ≤ l.length)
    {w : V} (hw : G.Adj w (l.head hne)) : w ∈ l := by
  by_contra hnot
  have hc' : (w :: l).IsChain G.Adj := by
    rw [List.isChain_cons]
    exact ⟨fun y hy => by
      rw [List.head?_eq_some_head hne, Option.mem_some_iff] at hy
      rwa [← hy], hc⟩
  have hnd' : (w :: l).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
  have hle := hmax (w :: l) hc' hnd'
  simp at hle

/-- In a connected graph, any nonempty proper subset of vertices has an edge crossing out. -/
lemma exists_cross_edge [Fintype V] [DecidableEq V] (hconn : G.Connected) {s : List V} (hs : s ≠ [])
    (hlt : s.length < Fintype.card V) (hnd : s.Nodup) :
    ∃ w ∈ (Finset.univ : Finset V), w ∉ s ∧ ∃ x ∈ s, G.Adj w x := by
  have hne_univ : s.toFinset ≠ Finset.univ := by
    intro h
    have hc : s.toFinset.card = Fintype.card V := by rw [h, Finset.card_univ]
    rw [List.toFinset_card_of_nodup hnd] at hc
    omega
  obtain ⟨u, hu⟩ : ∃ u : V, u ∉ s := by
    by_contra! hall
    apply hne_univ
    ext x
    simp [hall x]
  let a : V := s.head hs
  obtain ⟨p⟩ := hconn.preconnected u a
  have aux : ∀ {x y : V} (q : G.Walk x y), x ∉ s → y ∈ s → ∃ w, w ∉ s ∧ ∃ z ∈ s, G.Adj w z := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact absurd hy hx
    | @cons x z y hxz q' ih =>
      intro hx hy
      by_cases hz : z ∈ s
      · exact ⟨x, hx, z, hz, hxz⟩
      · exact ih hz hy
  obtain ⟨w, hw, z, hz, hadj⟩ := aux p hu (List.head_mem hs)
  exact ⟨w, Finset.mem_univ w, hw, z, hz, hadj⟩

/-- A cycle `c` (adjacent chain with `c.getLast ~ c.head`) cannot be strictly shorter
    than `Fintype.card V` if it has maximum path length in a connected graph. -/
lemma cycle_length_eq_card [Fintype V] [DecidableEq V] (hconn : G.Connected) {c : List V} (hcne : c ≠ [])
    (hcc : c.IsChain G.Adj) (hnd : c.Nodup) (hclose : G.Adj (c.getLast hcne) (c.head hcne))
    (hmax : ∀ l' : List V, l'.IsChain G.Adj → l'.Nodup → l'.length ≤ c.length) :
    c.length = Fintype.card V := by
  by_contra hne_len
  have hlt : c.length < Fintype.card V := lt_of_le_of_ne hnd.length_le_card hne_len
  obtain ⟨w, _, hw_not, x, hx_mem, hwx⟩ := exists_cross_edge hconn hcne hlt hnd
  obtain ⟨r, hr, hxr⟩ := List.getElem_of_mem hx_mem
  have hwx' : G.Adj w (c.get ⟨r, hr⟩) := by simpa [hxr] using hwx
  let a := c.drop r
  let b := c.take r
  have ha_len : a.length = c.length - r := by simp [a]
  have ha_ne : a ≠ [] := fun e => by have := congrArg List.length e; simp [ha_len] at this; omega
  have ha_head : a.head ha_ne = c.get ⟨r, hr⟩ := by
    rw [List.head_eq_getElem_zero]
    simp [a]
  let rot := a ++ b
  have hrot_perm : rot.Perm c :=
    List.perm_append_comm.trans (by rw [List.take_append_drop])
  have hrot_nd : rot.Nodup := hrot_perm.nodup_iff.mpr hnd
  have hrot_len : rot.length = c.length := hrot_perm.length_eq
  have hrot_ne : rot ≠ [] := fun e => by simp [e] at hrot_len; exact hcne (List.eq_nil_of_length_eq_zero hrot_len.symm)
  have hrot_head : rot.head hrot_ne = c.get ⟨r, hr⟩ := by
    exact (List.head_append_of_ne_nil ha_ne).trans ha_head
  have hrot_chain : rot.IsChain G.Adj := by
    by_cases hr0 : r = 0
    · simp [rot, a, b, hr0, hcc]
    · have hb_len : b.length = r := by simp [b]; omega
      have hb_ne : b ≠ [] := fun e => by have := congrArg List.length e; simp [hb_len] at this; omega
      have ha_last : a.getLast ha_ne = c.getLast hcne := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        simp [a, ha_len]; congr 1; omega
      have hb_head : b.head hb_ne = c.head hcne := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
        simp [b]
      exact isChain_append ha_ne hb_ne (isChain_drop hcc r) (isChain_take hcc r)
        (by rw [ha_last, hb_head]; exact hclose)
  have hw_not_rot : w ∉ rot := fun h => hw_not (hrot_perm.subset h)
  have hc' : (w :: rot).IsChain G.Adj := by
    rw [List.isChain_cons]
    exact ⟨fun y hy => by
      rw [List.head?_eq_some_head hrot_ne, Option.mem_some_iff] at hy
      rw [← hy, hrot_head]; exact hwx', hrot_chain⟩
  have hle := hmax (w :: rot) hc' (List.nodup_cons.mpr ⟨hw_not_rot, hrot_nd⟩)
  simp [hrot_len] at hle

/-- Neighbors in the original list of a set of its vertices. -/
lemma positions [DecidableEq V] (S : Finset V) (l : List V) (hne : l ≠ []) :
    ∃ T : Finset V, T.card + (if l.head hne ∈ S then 1 else 0) ≤
      2 * l.countP (fun x => decide (x ∈ S)) ∧
      l.IsChain (fun a b => (a ∈ S → b ∈ T) ∧ (b ∈ S → a ∈ T)) := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    cases l with
    | nil =>
      refine ⟨∅, ?_, List.isChain_singleton _⟩
      by_cases h : x ∈ S <;> simp [h]
    | cons y t =>
      obtain ⟨T, ht, hc⟩ := ih (by simp)
      let B : Finset V := (if x ∈ S then {y} else ∅) ∪ (if y ∈ S then {x} else ∅)
      refine ⟨T ∪ B, ?_, List.isChain_cons_cons.mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
      · have hb := card_union_le T B
        have hb' : B.card ≤ (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) := by
          unfold B
          refine (card_union_le _ _).trans ?_
          split_ifs <;> simp
        rw [List.countP_cons]
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
          simp only [List.head_cons, decide_eq_true_eq, hx, hy, if_true, if_false] at ht hb' ⊢ <;>
          omega
      · intro h
        simp [B, h]
      · intro h
        simp [B, h]
      · exact hc.imp (fun a b h => ⟨fun ha => mem_union_left _ (h.1 ha),
          fun hb => mem_union_left _ (h.2 hb)⟩)

lemma bridge {R : V → V → Prop} {a b : List V} (ha : a ≠ []) (hb : b ≠ [])
    (hc : (a ++ b).IsChain R) : R (a.getLast ha) (b.head hb) := by
  apply (List.isChain_append.mp hc).2.2
  · rw [List.getLast?_eq_some_getLast ha]; simp
  · rw [List.head?_eq_some_head hb]; simp

lemma join_chain {R : V → V → Prop} {a b : List V} (ha : a ≠ []) (hb : b ≠ [])
    (hca : a.IsChain R) (hcb : b.IsChain R) (hlink : R (a.getLast ha) (b.head hb)) :
    (a ++ b).IsChain R := by
  rw [List.isChain_append]
  refine ⟨hca, hcb, fun x hx y hy => ?_⟩
  rw [List.getLast?_eq_some_getLast ha, Option.mem_some_iff] at hx
  rw [List.head?_eq_some_head hb, Option.mem_some_iff] at hy
  rwa [← hx, ← hy]

/-- Reverse a proper prefix whenever its first vertex is adjacent to the
first vertex of the remaining suffix. The last vertex stays fixed. -/
lemma rotations [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (l : List V) (hne : l ≠ [])
    (hnd : l.Nodup) (hc : l.IsChain G.Adj)
    (hmax : ∀ q : List V, q.IsChain G.Adj → q.Nodup → q.length ≤ l.length) :
    ∃ S : Finset V, G.degree (l.head hne) ≤ S.card ∧
      (∀ x ∈ S, ∃ q : List V, ∃ hq : q ≠ [], q.Perm l ∧ q.IsChain G.Adj ∧
        q.head hq = x ∧ q.getLast hq = l.getLast hne) ∧
      (univ.filter fun x => x ∉ S ∧ ∃ y ∈ S, G.Adj x y).card < 2 * S.card := by
  let R := fun p q : List V => ∃ a b : List V, ∃ (ha : a ≠ []) (hb : b ≠ []),
    p = a ++ b ∧ q = a.reverse ++ b ∧ G.Adj (a.head ha) (b.head hb)
  let S := univ.filter fun x : V => ∃ q : List V, Relation.ReflTransGen R l q ∧ x ∈ q.head?
  have hs {q : List V} (h : Relation.ReflTransGen R l q) (hq : q ≠ []) : q.head hq ∈ S :=
    mem_filter.mpr ⟨mem_univ _, q, h, by rw [List.head?_eq_some_head hq]; simp⟩
  have hstart : l.head hne ∈ S := hs Relation.ReflTransGen.refl hne
  have spec {q : List V} (h : Relation.ReflTransGen R l q) :
      q.Perm l ∧ q.IsChain G.Adj ∧ q.getLast? = l.getLast? := by
    induction h with
    | refl => exact ⟨List.Perm.refl _, hc, rfl⟩
    | tail h step ih =>
      obtain ⟨a,b,ha,hb,rfl,rfl,hadj⟩ := step
      obtain ⟨ca,cb,_⟩ := List.isChain_append.mp ih.2.1
      refine ⟨((List.reverse_perm a).append_right b).trans ih.1, ?_, ?_⟩
      · refine isChain_append (by simp [ha]) hb (isChain_reverse ca) cb ?_
        simpa using hadj
      · rw [List.getLast?_append_of_ne_nil _ hb, ← List.getLast?_append_of_ne_nil a hb]
        exact ih.2.2
  have cut {a b : List V} (ha : a ≠ []) (hb : b ≠ [])
      (h : Relation.ReflTransGen R l (a ++ b)) (hadj : G.Adj (a.head ha) (b.head hb)) :
      a.getLast ha ∈ S := by
    have hr : Relation.ReflTransGen R l (a.reverse ++ b) :=
      h.tail ⟨a,b,ha,hb,rfl,rfl,hadj⟩
    have hw := hs hr (by simp [hb])
    rw [List.head_append_of_ne_nil (by simp [ha] : a.reverse ≠ [])] at hw
    simpa using hw
  have pred {q : List V} (h : Relation.ReflTransGen R l q) (hq : q ≠ []) :
      q.IsChain (fun x y => G.Adj (q.head hq) y → x ∈ S) := by
    rw [List.isChain_iff_forall_rel_of_append_cons_cons]
    intro x y a b he hadj
    have he' : q = (a ++ [x]) ++ y :: b := by simp [he]
    have hfirst : q.head hq = (a ++ [x]).head (by simp) := by
      subst q
      cases a <;> rfl
    rw [hfirst] at hadj
    have ht := cut (a := a ++ [x]) (b := y :: b) (by simp) (by simp) (he' ▸ h) hadj
    simpa using ht
  refine ⟨S, ?_, ?_, ?_⟩
  · let A := G.neighborFinset (l.head hne)
    have hA : A ⊆ l.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (adj_head_mem_of_longest hne hc hnd hmax
        ((G.mem_neighborFinset _ _).mp hx).symm)
    have hcount := OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R1_H2_R1.predecessor_count A S l hne hnd
      ((pred .refl hne).imp (fun x y h hy => h ((G.mem_neighborFinset _ _).mp hy)))
    have ha : l.head hne ∉ A := by simp [A]
    rw [inter_eq_right.mpr hA, if_neg ha, add_zero] at hcount
    exact le_trans (le_of_eq (G.card_neighborFinset_eq_degree _).symm)
      ((Nat.le_add_right _ _).trans (hcount.trans (card_le_card inter_subset_right)))
  · intro x hx
    obtain ⟨q, h, hxq⟩ := (mem_filter.mp hx).2
    have hq : q ≠ [] := by intro he; simp [he] at hxq
    obtain ⟨hp, hch, hlast⟩ := spec h
    rw [List.head?_eq_some_head hq, Option.mem_some_iff] at hxq
    rw [List.getLast?_eq_some_getLast hq, List.getLast?_eq_some_getLast hne] at hlast
    exact ⟨q, hq, hp, hch, hxq, Option.some.inj hlast⟩
  · obtain ⟨T,hT,hchain⟩ := positions S l hne
    let B := fun x y : V => (x ∈ S → y ∈ T ∪ S) ∧ (y ∈ S → x ∈ T ∪ S)
    have inv {q : List V} (h : Relation.ReflTransGen R l q) : q.IsChain B := by
      induction h with
      | refl =>
        exact hchain.imp (fun x y h => ⟨fun hx => mem_union_left _ (h.1 hx),
          fun hy => mem_union_left _ (h.2 hy)⟩)
      | tail h step ih =>
        obtain ⟨a,b,ha,hb,rfl,rfl,hadj⟩ := step
        have hlast := cut ha hb h hadj
        have hfirst := hs h (by simp [hb])
        rw [List.head_append_of_ne_nil ha] at hfirst
        have hnext := (bridge ha hb ih).1 hlast
        obtain ⟨ca,cb,_⟩ := List.isChain_append.mp ih
        refine join_chain (by simp [ha]) hb ?_ cb ?_
        · rw [List.isChain_reverse]
          exact ca.imp (fun x y h => ⟨h.2, h.1⟩)
        · rw [List.getLast_reverse]
          exact ⟨fun _ => hnext, fun _ => mem_union_right _ hfirst⟩
    have hbound : T.card < 2 * S.card := by
      rw [if_pos hstart, ← hnd.card_eq_countP (P := fun x => x ∈ S)] at hT
      have hsub : l.toFinset.filter (fun x => x ∈ S) ⊆ S := fun _ h => (mem_filter.mp h).2
      have := card_le_card hsub
      omega
    refine lt_of_le_of_lt (card_le_card ?_) hbound
    intro x hx
    obtain ⟨hxS, y, hy, hxy⟩ := (mem_filter.mp hx).2
    obtain ⟨q,h,hyq⟩ := (mem_filter.mp hy).2
    have hq : q ≠ [] := by intro he; simp [he] at hyq
    rw [List.head?_eq_some_head hq, Option.mem_some_iff] at hyq
    obtain ⟨hp, hch, _⟩ := spec h
    have hxq := adj_head_mem_of_longest hq hch (hp.nodup_iff.mpr hnd)
      (fun t ht hn => (hmax t ht hn).trans_eq hp.length_eq.symm) (hyq ▸ hxy : G.Adj x (q.head hq))
    obtain ⟨a,b,he⟩ := List.append_of_mem hxq
    have ha : a ≠ [] := by
      intro he'
      subst a
      have hhead : q.head hq = x := by simp [he]
      exact hxS (hhead ▸ hs h hq)
    have hp' : (a ++ x :: b).IsChain (fun u v => G.Adj y v → u ∈ S) := by
      have ht := pred h hq
      rw [hyq, he] at ht
      exact ht
    have hu := bridge ha (List.cons_ne_nil x b) hp' hxy.symm
    have ht := (bridge ha (List.cons_ne_nil x b) (he ▸ inv h : (a ++ x :: b).IsChain B)).1 hu
    exact (mem_union.mp ht).resolve_right hxS

/-- Rotate at a neighbor of the head that is at least two steps away from it.
The new endpoint is different from both old endpoints. -/
lemma long_side (E : Finset V) {a b : List V} {y : V}
    (hn : (a ++ y :: b).Nodup) (hc : (a ++ y :: b).IsChain G.Adj)
    (ha : 2 ≤ a.length)
    (hm : ∀ q : List V, ∀ hq : q ≠ [], q.Perm (a ++ y :: b) → q.IsChain G.Adj → q.head hq ∈ E)
    (hy : G.Adj ((a ++ y :: b).head (by simp)) y) :
    ∃ z ∈ E, G.Adj y z ∧ z ≠ (a ++ y :: b).head (by simp) ∧
      z ≠ (a ++ y :: b).getLast (by simp) := by
  have ha' : a ≠ [] := by intro h; simp [h] at ha
  have hb := List.cons_ne_nil y b
  rw [List.head_append_of_ne_nil ha'] at hy ⊢
  obtain ⟨ca,cb,_⟩ := List.isChain_append.mp hc
  have hp := (List.reverse_perm a).append_right (y :: b)
  have har : a.reverse ≠ [] := by simp [ha']
  have ht := hm _ (by simp) hp (isChain_append har hb (isChain_reverse ca) cb (by simpa using hy))
  rw [List.head_append_of_ne_nil har, List.head_reverse] at ht
  refine ⟨_,ht,(bridge ha' hb hc).symm,?_,?_⟩
  · intro h
    obtain ⟨x,hx⟩ := ((List.nodup_append.mp hn).1.head_eq_getLast_iff ha').mp h.symm
    simp [hx] at ha
  · intro h
    have hd := hp.nodup_iff.mpr hn
    have he : (a.reverse ++ y :: b).head (by simp) = (a.reverse ++ y :: b).getLast (by simp) := by
      rw [List.head_append_of_ne_nil har, List.head_reverse]
      simpa using h
    obtain ⟨x,hx⟩ := (hd.head_eq_getLast_iff (by simp)).mp he
    have hh := congrArg List.length hx
    simp at hh
    omega

lemma third (E : Finset V) {q : List V} (hq : q ≠ []) (hn : q.Nodup)
    (hc : q.IsChain G.Adj) (hl : 4 ≤ q.length)
    (hm : ∀ t : List V, ∀ ht : t ≠ [], t.Perm q → t.IsChain G.Adj → t.head ht ∈ E)
    (y : V) (hy : y ∈ q) (hxy : G.Adj (q.head hq) y) (hsy : G.Adj (q.getLast hq) y) :
    ∃ z ∈ E, G.Adj y z ∧ z ≠ q.head hq ∧ z ≠ q.getLast hq := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hy
  by_cases ha : 2 ≤ a.length
  · exact long_side E hn hc ha hm hxy
  have hb : 2 ≤ b.reverse.length := by simp at hl ⊢; omega
  have hp : (b.reverse ++ y :: a.reverse).Perm (a ++ y :: b) := by
    simpa using List.reverse_perm (a ++ y :: b)
  have hc' : (b.reverse ++ y :: a.reverse).IsChain G.Adj := by simpa using isChain_reverse hc
  have hh : (b.reverse ++ y :: a.reverse).head (by simp) = (a ++ y :: b).getLast hq := by
    rw [List.getLast_eq_head_reverse]
    simp
  have ht : (b.reverse ++ y :: a.reverse).getLast (by simp) = (a ++ y :: b).head hq := by
    rw [List.getLast_eq_head_reverse]
    simp
  obtain ⟨z,hz,hzy,h1,h2⟩ := long_side E (hp.nodup_iff.mpr hn) hc' hb
    (fun t h p => hm t h (p.trans hp)) (by rw [hh];exact hsy)
  rw [hh] at h1
  rw [ht] at h2
  exact ⟨z,hz,hzy,h2,h1⟩

end PathDegree

open PathDegree

theorem OMA.solution : OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R1_H2_R1.H2 := by
  intro V _ _ G _ d hd hr hconn hno
  obtain ⟨l,hne,hc,hnd,hmax⟩ := exists_longest_path (G := G) hconn.nonempty
  have hlt : l.length < Fintype.card V :=
    lt_of_le_of_ne hnd.length_le_card (fun he => hno (hamiltonian_of_list l hne hc hnd he))
  let E := univ.filter fun s : V =>
    ∃ q : List V, ∃ hq : q ≠ [], q.Perm l ∧ q.IsChain G.Adj ∧ q.head hq = s
  have hmem {q : List V} (hq : q ≠ []) (hp : q.Perm l) (hch : q.IsChain G.Adj) :
      q.head hq ∈ E := mem_filter.mpr ⟨mem_univ _, q, hq, hp, hch, rfl⟩
  have hsub : E ⊆ l.toFinset := by
    intro s hs
    obtain ⟨q,hq,hp,_,rfl⟩ := (mem_filter.mp hs).2
    exact List.mem_toFinset.mpr (hp.subset (List.head_mem hq))
  have hadj : ∀ s ∈ E, G.neighborFinset s ⊆ l.toFinset := by
    intro s hs y hy
    obtain ⟨q,hq,hp,hch,rfl⟩ := (mem_filter.mp hs).2
    have hm : ∀ t : List V, t.IsChain G.Adj → t.Nodup → t.length ≤ q.length :=
      fun t ht hn => (hmax t ht hn).trans_eq hp.length_eq.symm
    exact List.mem_toFinset.mpr (hp.subset (adj_head_mem_of_longest hq hch
      (hp.nodup_iff.mpr hnd) hm ((G.mem_neighborFinset _ _).mp hy).symm))
  refine ⟨l,hne,E,hc,hnd,hlt,hmem hne (.refl _) hc,?_,hsub,hadj,?_⟩
  · rw [List.getLast_eq_head_reverse]
    exact hmem (q := l.reverse) (by simp [hne]) (List.reverse_perm l) (isChain_reverse hc)
  intro s hs
  obtain ⟨q,hq,hp,hch,he⟩ := (mem_filter.mp hs).2
  let r := q.reverse
  have rne : r ≠ [] := by simp [r, hq]
  have rp : r.Perm l := (List.reverse_perm q).trans hp
  have hlast : r.getLast rne = s := by simpa [r] using he
  have rm : ∀ t : List V, t.IsChain G.Adj → t.Nodup → t.length ≤ r.length :=
    fun t ht hn => (hmax t ht hn).trans_eq rp.length_eq.symm
  obtain ⟨S,hsz,hw,hb⟩ := rotations r rne (rp.nodup_iff.mpr hnd) (isChain_reverse hch) rm
  rw [hr] at hsz
  have hse : S ⊆ E := by
    intro x hx
    obtain ⟨t,ht,htp,htc,rfl,_⟩ := hw x hx
    exact hmem ht (htp.trans rp) htc
  have hnot : s ∉ S := by
    intro hs'
    obtain ⟨t,ht,htp,htc,hhead,htlast⟩ := hw s hs'
    have htn := htp.nodup_iff.mpr (rp.nodup_iff.mpr hnd)
    obtain ⟨x,hx⟩ := (htn.head_eq_getLast_iff ht).mp (hhead.trans (htlast.trans hlast).symm)
    have hsl := (card_le_card (hse.trans hsub)).trans_eq (List.toFinset_card_of_nodup hnd)
    have hh := (htp.trans rp).length_eq
    rw [hx, List.length_singleton] at hh
    omega
  refine ⟨S,hse,hsz,hnot,?_,hb,?_⟩
  · refine disjoint_left.mpr ?_
    intro x hx hnx
    obtain ⟨t,ht,htp,htc,hhead,htlast⟩ := hw x hx
    have htl := htp.trans rp
    have hclose : G.Adj (t.getLast ht) (t.head ht) := by
      rw [htlast, hlast, hhead]
      exact (G.mem_neighborFinset _ _).mp hnx
    have hh := cycle_length_eq_card hconn ht htc (htl.nodup_iff.mpr hnd) hclose
      (fun a ha hn => (hmax a ha hn).trans_eq htl.length_eq.symm)
    exact hlt.ne (htl.length_eq.symm.trans hh)

  · intro x hx y hxy hsy
    obtain ⟨t,ht,htp,htc,hhead,htlast⟩ := hw x hx
    have htl := htp.trans rp
    have hsz' := card_le_card ((insert_subset hs hse).trans hsub)
    rw [card_insert_of_notMem hnot,List.toFinset_card_of_nodup hnd,← htl.length_eq] at hsz'
    have hym := htl.symm.subset (List.mem_toFinset.mp (hadj s hs ((G.mem_neighborFinset _ _).mpr hsy)))
    rw [← hhead] at hxy ⊢
    rw [← hlast, ← htlast] at hsy ⊢
    exact third E ht (htl.nodup_iff.mpr hnd) htc (by omega)
      (fun _ hu hup => hmem hu (hup.trans htl)) y hym hxy hsy
