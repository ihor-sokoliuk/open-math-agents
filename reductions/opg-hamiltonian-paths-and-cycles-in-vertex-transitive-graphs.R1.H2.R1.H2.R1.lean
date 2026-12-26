import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R1
import Mathlib

/-!
# Simultaneous endpoint restrictions for a longest path

Credit: @ihor-sokoliuk
The regular even-order branch is due to @galkatz373 in
reductions/opg-hamiltonian-paths-and-cycles-in-vertex-transitive-graphs.R1.H2.R1.lean.
-/

open Finset OMA.S_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs

namespace OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R1_H2_R1

/-- The remaining even-order case with an endpoint cut and a Pósa set for each endpoint. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    4 ≤ Fintype.card V → Even (Fintype.card V) →
    3 ≤ d → G.IsRegularOfDegree d → G.Connected → IsVertexTransitive G →
    2 * d + 6 ≤ Fintype.card V →
    (∃ (w : V) (E : Finset V), w ∉ E ∧ Disjoint E (G.neighborFinset w) ∧
      d + 1 ≤ E.card ∧ E.card + d + 1 ≤ Fintype.card V ∧
      E.card * (2 * d + 1 - E.card) ≤ (Fintype.card V - E.card - 2) * d ∧
      (∀ s ∈ E, ∃ S : Finset V, S ⊆ E ∧ d ≤ S.card ∧ s ∉ S ∧
        Disjoint S (G.neighborFinset s) ∧
        (univ.filter fun x => x ∉ S ∧ ∃ y ∈ S, G.Adj x y).card < 2 * S.card ∧
        (∀ x ∈ S, ∀ y, G.Adj x y → G.Adj s y → ∃ z ∈ E, G.Adj y z ∧ z ≠ x ∧ z ≠ s))) →
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian

/-- Path and endpoint data in a nontraceable regular connected graph.
No transitivity or parity assumption is needed for the rotations. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    3 ≤ d → G.IsRegularOfDegree d → G.Connected →
    (¬ ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian) →
    ∃ (l : List V) (hne : l ≠ []) (E : Finset V),
      l.IsChain G.Adj ∧ l.Nodup ∧ l.length < Fintype.card V ∧
      l.head hne ∈ E ∧ l.getLast hne ∈ E ∧ E ⊆ l.toFinset ∧
      (∀ s ∈ E, G.neighborFinset s ⊆ l.toFinset) ∧
      (∀ s ∈ E, ∃ S : Finset V, S ⊆ E ∧ d ≤ S.card ∧ s ∉ S ∧
        Disjoint S (G.neighborFinset s) ∧
        (univ.filter fun x => x ∉ S ∧ ∃ y ∈ S, G.Adj x y).card < 2 * S.card ∧
        (∀ x ∈ S, ∀ y, G.Adj x y → G.Adj s y → ∃ z ∈ E, G.Adj y z ∧ z ≠ x ∧ z ≠ s))

/-- Inject selected vertices other than the first into their predecessors.
The last vertex cannot serve as a predecessor. -/
lemma predecessor_count {V : Type} [DecidableEq V] (P Q : Finset V) (l : List V)
    (hne : l ≠ []) (hnd : l.Nodup) (hc : l.IsChain (fun x y => y ∈ P → x ∈ Q)) :
    (l.toFinset ∩ P).card + (if l.getLast hne ∈ Q then 1 else 0) ≤
      (l.toFinset ∩ Q).card + (if l.head hne ∈ P then 1 else 0) := by
  have he (S : Finset V) : (l.toFinset ∩ S).card = l.countP (fun x => decide (x ∈ S)) := by
    rw [← hnd.card_eq_countP (P := fun x => x ∈ S)]
    congr 1
  rw [he, he]
  clear he hnd
  induction l with
  | nil => contradiction
  | cons x l ih =>
    cases l with
    | nil => by_cases hp : x ∈ P <;> by_cases hq : x ∈ Q <;> simp [hp, hq]
    | cons y t =>
      obtain ⟨hxy, htail⟩ := List.isChain_cons_cons.mp hc
      have h := ih (by simp) htail
      rw [List.countP_cons, List.getLast_cons_cons]
      conv_rhs => lhs; rw [List.countP_cons]
      simp only [List.head_cons, decide_eq_true_eq] at h ⊢
      rw [add_right_comm]
      have hle : (if y ∈ P then 1 else 0 : ℕ) ≤ (if x ∈ Q then 1 else 0) := by
        by_cases hy : y ∈ P
        · simp [hy, hxy hy]
        · simp [hy]
      exact Nat.add_le_add_right (h.trans (Nat.add_le_add_left hle _)) _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Count edges from A to B by their two ends. Saturation forces every B-neighbor
to belong to A. -/
lemma cut (A B : Finset V) {d : ℕ} (hr : G.IsRegularOfDegree d) :
    (∑ x ∈ A, (G.neighborFinset x ∩ B).card) ≤ B.card * d ∧
      (B.card * d ≤ (∑ x ∈ A, (G.neighborFinset x ∩ B).card) →
        ∀ y ∈ B, G.neighborFinset y ⊆ A) := by
  have hswap : (∑ x ∈ A, (G.neighborFinset x ∩ B).card) =
      ∑ y ∈ B, (G.neighborFinset y ∩ A).card := by
    have he (x : V) : G.neighborFinset x ∩ B = B.bipartiteAbove G.Adj x := by
      ext y
      simp [and_comm]
    have he' (y : V) : A.bipartiteBelow G.Adj y = G.neighborFinset y ∩ A := by
      ext x
      simp only [mem_bipartiteBelow, mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => ⟨h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm⟩⟩
    simp_rw [he]
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    simp_rw [he']
  have hu (y : V) (_ : y ∈ B) : (G.neighborFinset y ∩ A).card ≤ d :=
    (card_le_card inter_subset_left).trans_eq ((G.card_neighborFinset_eq_degree y).trans (hr y))
  have hc : B.card * d = ∑ _ ∈ B, d := by simp
  rw [hswap, hc]
  refine ⟨sum_le_sum hu, ?_⟩
  intro h y hy
  have hy' : d ≤ (G.neighborFinset y ∩ A).card := by
    by_contra! hlt
    exact (sum_lt_sum hu ⟨y, hy, hlt⟩).not_ge h
  have he : G.neighborFinset y ∩ A = G.neighborFinset y :=
    eq_of_subset_of_card_le inter_subset_left
      (((G.card_neighborFinset_eq_degree y).trans (hr y)).le.trans hy')
  exact inter_eq_left.mp he

lemma dense_bound {d : ℕ} (hvt : IsVertexTransitive G) (hr : G.IsRegularOfDegree d) (hd : 3 ≤ d)
    (l : List V) (hne : l ≠ []) (hc : l.IsChain G.Adj) (hnd : l.Nodup)
    (E : Finset V) (w : V) (hw : w ∉ l.toFinset) (hh : l.head hne ∈ E)
    (ht : l.getLast hne ∈ E) (he : E ⊆ l.toFinset)
    (hn : ∀ s ∈ E, G.neighborFinset s ⊆ l.toFinset)
    (hs : ∀ s ∈ E, ∃ S : Finset V, S ⊆ E ∧ d ≤ S.card ∧ s ∉ S ∧
        Disjoint S (G.neighborFinset s) ∧
        (univ.filter fun x => x ∉ S ∧ ∃ y ∈ S, G.Adj x y).card < 2 * S.card ∧
        (∀ x ∈ S, ∀ y, G.Adj x y → G.Adj s y → ∃ z ∈ E, G.Adj y z ∧ z ≠ x ∧ z ≠ s)) :
    Disjoint E (G.neighborFinset w) ∧ d + 1 ≤ E.card ∧ E.card + d + 1 ≤ Fintype.card V ∧
      E.card * (2 * d + 1 - E.card) ≤ (Fintype.card V - E.card - 2) * d ∧
      (E.card = d + 1 → E.card * d < (Fintype.card V - E.card - 2) * d) ∧
      (d = 3 → E.card = 6 → Fintype.card V = 10 → False) := by
  let A := insert w E
  let B := Aᶜ
  have hwE : w ∉ E := fun h => hw (he h)
  have hwb : G.neighborFinset w ⊆ B := by
    intro x hx
    have hxw := (G.mem_neighborFinset _ _).mp hx
    have hxe : x ∉ E := fun h => hw (hn x h ((G.mem_neighborFinset _ _).mpr hxw.symm))
    simp [B, A, hxe, hxw.ne.symm]
  have hwD : Disjoint E (G.neighborFinset w) := by
    refine disjoint_left.mpr (fun x hx h => ?_)
    exact (mem_compl.mp (hwb h)) (mem_insert_of_mem hx)
  have hsize : B.card = Fintype.card V - (E.card + 1) := by
    unfold B A
    rw [card_compl, card_insert_of_notMem hwE]
  have hdw : (G.neighborFinset w).card = d := (G.card_neighborFinset_eq_degree w).trans (hr w)
  have hlarge : d ≤ B.card := hdw.symm.le.trans (card_le_card hwb)
  have hsmall : d + 1 ≤ E.card := by
    obtain ⟨S, hS, hsd, hnot, _⟩ := hs _ hh
    have hi := card_le_card (show insert (l.head hne) S ⊆ E from insert_subset hh hS)
    rw [card_insert_of_notMem hnot] at hi
    omega
  have hlow (s : V) (h : s ∈ E) :
      2 * d + 1 - E.card ≤ (G.neighborFinset s ∩ B).card := by
    obtain ⟨S,hS,hsd,hnot,hdis,_⟩ := hs s h
    have hjoin : Disjoint (insert s S) (G.neighborFinset s) :=
      disjoint_insert_left.mpr ⟨by simp, hdis⟩
    have hsub : insert s S ∪ G.neighborFinset s ⊆ E ∪ (G.neighborFinset s ∩ B) := by
      intro y hy
      rcases mem_union.mp hy with hy | hy
      · exact mem_union_left _ (insert_subset h hS hy)
      by_cases hyE : y ∈ E
      · exact mem_union_left _ hyE
      have hne : y ≠ w := by intro eq; subst y; exact hw (hn s h hy)
      exact mem_union_right _ (mem_inter.mpr ⟨hy, by simp [B, A, hne, hyE]⟩)
    have hcard := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_union_of_disjoint hjoin, card_insert_of_notMem hnot,
      G.card_neighborFinset_eq_degree, hr] at hcard
    omega
  obtain ⟨hub,hsat⟩ := cut A B hr
  have hl : d + E.card * (2 * d + 1 - E.card) ≤
      ∑ s ∈ A, (G.neighborFinset s ∩ B).card := by
    unfold A
    rw [sum_insert hwE, inter_eq_left.mpr hwb, hdw]
    exact Nat.add_le_add_left (by simpa using sum_le_sum hlow) _
  have hcount : B.card * d = d + (Fintype.card V - E.card - 2) * d := by
    rw [show B.card = (Fintype.card V - E.card - 2) + 1 by omega]
    ring
  have hineq := hl.trans hub
  rw [hcount] at hineq
  refine ⟨hwD, hsmall, by omega, by omega, ?_, ?_⟩
  swap
  · intro hd3 he6 hn10
    subst hd3
    have hb3 : B.card = 3 := by omega
    have heq : B.card * 3 ≤ (∑ x ∈ A, (G.neighborFinset x ∩ B).card) :=
      le_trans (by rw [hb3, he6]) hl
    have hfull := hsat heq
    have hB : G.neighborFinset w = B :=
      eq_of_subset_of_card_le hwb (by rw [hdw,hb3])
    have htri (y x s : V) (hx : G.Adj y x) (hz : G.Adj y s) : ¬G.Adj s x := by
      obtain ⟨f,hf⟩ := hvt y w
      have hfx : f x ∈ B := by
        rw [← hB, SimpleGraph.mem_neighborFinset, ← hf]
        exact f.map_rel_iff.mpr hx
      have hfs : f s ∈ B := by
        rw [← hB, SimpleGraph.mem_neighborFinset, ← hf]
        exact f.map_rel_iff.mpr hz
      intro had
      exact (mem_compl.mp hfx) (hfull _ hfs ((G.mem_neighborFinset _ _).mpr (f.map_rel_iff.mpr had)))
    have htwo (s : V) (h : s ∈ E) : (G.neighborFinset s ∩ E).card = 2 := by
      have hle (x : V) (hx : x ∈ E) : 1 ≤ (G.neighborFinset x ∩ B).card := by
        simpa [he6] using hlow x hx
      have h1 : (G.neighborFinset s ∩ B).card = 1 := by
        refine le_antisymm ?_ (hle s h)
        by_contra! hlt
        have hh' := sum_lt_sum hle ⟨s,h,hlt⟩
        unfold A at hub
        rw [sum_insert hwE, inter_eq_left.mpr hwb,hdw,hb3] at hub
        simp only [sum_const,smul_eq_mul,mul_one,he6] at hh'
        omega
      have ht : G.neighborFinset s \ E = G.neighborFinset s ∩ B := by
        ext y
        by_cases hy : y = w
        · subst y
          have hsw : w ∉ G.neighborFinset s := fun h' => hw (hn s h h')
          simp [hsw]
        · simp [B,A,hy]
      have hpart := card_inter_add_card_sdiff (G.neighborFinset s) E
      rw [ht,h1,G.card_neighborFinset_eq_degree,hr] at hpart
      omega
    let y := l.head hne
    obtain ⟨x,hx,s,hz,hxs⟩ := one_lt_card.mp
      (show 1 < (G.neighborFinset y ∩ E).card by rw [htwo y hh];decide)
    obtain ⟨hxy,hxE⟩ := mem_inter.mp hx
    obtain ⟨hsy,hsE⟩ := mem_inter.mp hz
    rw [SimpleGraph.mem_neighborFinset] at hxy hsy
    obtain ⟨S,hS,h3,hnot,hdis,_,hthird⟩ := hs s hsE
    have havoid : S = E \ insert s (G.neighborFinset s ∩ E) := by
      apply eq_of_subset_of_card_le
      · intro t ht
        refine mem_sdiff.mpr ⟨hS ht,fun h => ?_⟩
        rcases mem_insert.mp h with eq|had
        · exact hnot (eq ▸ ht)
        · exact disjoint_left.mp hdis ht (mem_inter.mp had).1
      · rw [card_sdiff_of_subset (insert_subset hsE inter_subset_right),
          card_insert_of_notMem (by simp), htwo s hsE,he6]
        exact h3
    have hxS : x ∈ S := by
      rw [havoid]
      simp [hxE,hxs,htri y x s hxy hsy]
    obtain ⟨z,hze,hyz,hzx,hzs⟩ := hthird x hxS y hxy.symm hsy.symm
    have heq' : ({x,s} : Finset V) = G.neighborFinset y ∩ E := by
      apply eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hz))
      rw [htwo y hh]
      simp [hxs]
    have hz' : z ∈ G.neighborFinset y ∩ E := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hyz,hze⟩
    simp [← heq',hzx,hzs] at hz'
  intro hEq
  have hm : 2 * d + 1 - E.card = d := by omega
  rw [hm] at hl
  by_contra! hf
  have hfull := hsat (by rw [hcount]; exact (Nat.add_le_add_left hf _).trans hl)
  have hchain : l.IsChain (fun x y => y ∈ B → x ∈ E) := by
    refine hc.imp_of_mem_imp ?_
    intro x y hx _ hxy hy
    have ha := hfull y hy ((G.mem_neighborFinset _ _).mpr hxy.symm)
    exact (mem_insert.mp ha).resolve_left (fun ex => hw (ex ▸ List.mem_toFinset.mpr hx))
  have hnot : l.head hne ∉ B := fun h => (mem_compl.mp h) (mem_insert_of_mem hh)
  have hpos := predecessor_count B E l hne hnd hchain
  rw [if_pos ht, if_neg hnot, inter_eq_right.mpr he] at hpos
  have hsat' (s : V) (h : s ∈ E) : G.neighborFinset s ⊆ l.toFinset ∩ B := by
    have hbnd := hlow s h
    rw [hm] at hbnd
    have hi : G.neighborFinset s ∩ B = G.neighborFinset s :=
      eq_of_subset_of_card_le inter_subset_left
        (((G.card_neighborFinset_eq_degree s).trans (hr s)).le.trans hbnd)
    exact subset_inter (hn s h) (inter_eq_left.mp hi)
  have hfinal := (cut E (l.toFinset ∩ B) hr).1
  have htot : E.card * d ≤ ∑ s ∈ E, (G.neighborFinset s ∩ (l.toFinset ∩ B)).card := by
    calc
      _ = ∑ _ ∈ E, d := by simp
      _ ≤ _ := sum_le_sum (fun i hi => by rw [inter_eq_left.mpr (hsat' i hi),
        G.card_neighborFinset_eq_degree, hr])
  have := Nat.le_of_mul_le_mul_right (htot.trans hfinal) (by omega : 0 < d)
  omega

lemma sparse {n d e : ℕ} (hd : 3 ≤ d) (hev : Even n) (hlo : d + 1 ≤ e)
    (hhi : e + d + 1 ≤ n) (hcut : e * (2 * d + 1 - e) ≤ (n - e - 2) * d)
    (htight : e = d + 1 → e * d < (n - e - 2) * d) (hexc : d = 3 → e = 6 → n = 10 → False) :
    2 * d + 6 ≤ n := by
  rcases hev with ⟨m,hm⟩
  by_cases h : 2 * d + 6 ≤ n
  · exact h
  have hn : n ≤ 2 * d + 4 := by omega
  rcases (show e = d + 1 ∨ e = d + 2 ∨ e = d + 3 by omega) with he|he|he
  · have := Nat.lt_of_mul_lt_mul_right (htight he)
    omega
  · have hu := hcut.trans (Nat.mul_le_mul_right d (show n - e - 2 ≤ d by omega))
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hd
    rw [show 2 * d + 1 - e = a + 2 by omega, he, ha] at hu
    nlinarith
  · have htop : n = 2 * d + 4 := by omega
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hd
    rw [show 2 * d + 1 - e = a + 1 by omega, show n - e - 2 = a + 2 by omega, he, ha] at hcut
    have : a = 0 := by nlinarith
    exact (hexc (by omega) (by omega) (by omega)).elim

theorem main : H1 → H2 → OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R1.H2 := by
  intro sparseCase paths V _ _ G _ d h4 hev hd hr hc hvt
  by_contra hno
  obtain ⟨l,hne,E,hch,hnd,hlt,hh,ht,he,hn,hs⟩ := paths V G d hd hr hc hno
  have hmiss : ∃ w : V, w ∉ l.toFinset := by
    by_contra! h
    have hall : l.toFinset = univ := eq_univ_of_forall h
    have := List.toFinset_card_of_nodup hnd
    rw [hall, card_univ] at this
    omega
  obtain ⟨w,hw⟩ := hmiss
  obtain ⟨hdis,hlo,hhi,hcap,htight,hexc⟩ := dense_bound hvt hr hd l hne hch hnd E w hw hh ht he hn hs
  exact hno (sparseCase V G d h4 hev hd hr hc hvt (sparse hd hev hlo hhi hcap htight hexc)
    ⟨w,E,fun h => hw (he h),hdis,hlo,hhi,hcap,hs⟩)

end OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R1_H2_R1

