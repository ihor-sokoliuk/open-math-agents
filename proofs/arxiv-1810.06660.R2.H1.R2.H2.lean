import OMAReductions.R_arxiv_1810_06660_R2_H1_R2

/-!
# Match vertices across the half-order degree threshold

Credit: @ihor-sokoliuk

The Tutte argument is from the credited source below. We extract a
partner involution to enable changes along alternating four-cycles.
-/

namespace HalfOrder

open Finset SimpleGraph

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3cdddb8a9d3b2c9c221d438f331480fbcab5d01f/reductions/arxiv-1810.06660.R1.H1.R1.H1.R1.lean (via LTS Wiki)
-- Credit: @ordinarybob
lemma component_size {n h : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (deg : ∀ v, h ≤ G.degree v) (u : Set (Fin n))
    (C : (((⊤ : G.Subgraph).deleteVerts u).coe).ConnectedComponent) :
    h+1 ≤ u.ncard+C.supp.ncard := by
  classical
  let E := (⊤ : G.Subgraph).deleteVerts u
  obtain ⟨v,hv⟩ := C.nonempty_supp
  let A := C.supp.toFinset.image (fun x : E.verts => (x:Fin n))
  have sizeA : A.card=C.supp.ncard := by
    rw [show A.card=C.supp.toFinset.card from card_image_of_injective _ Subtype.val_injective]
    exact (Set.ncard_eq_toFinset_card' C.supp).symm
  have N : insert (v:Fin n) (G.neighborFinset v) ⊆ u.toFinset ∪ A := by
    intro y hy
    rcases mem_insert.mp hy with e|e
    · subst y;apply mem_union_right;exact mem_image.mpr ⟨v,Set.mem_toFinset.mpr hv,rfl⟩
    · by_cases yu : y∈u
      · exact mem_union_left _ (Set.mem_toFinset.mpr yu)
      · have yw : y∈E.verts := by simp [E,yu]
        let y' : E.verts := ⟨y,yw⟩
        have vw : (v:Fin n)∉u := v.prop.2
        have a : E.coe.Adj v y' := by
          change E.Adj v y
          rw [show E=(⊤ : G.Subgraph).deleteVerts u from rfl,Subgraph.deleteVerts_adj]
          exact ⟨Set.mem_univ _,vw,Set.mem_univ _,yu,(G.mem_neighborFinset _ _).mp e⟩
        apply mem_union_right
        exact mem_image.mpr ⟨y',Set.mem_toFinset.mpr ((C.mem_supp_congr_adj a).mp hv),rfl⟩
  have sz := (card_le_card N).trans (card_union_le _ _)
  rw [card_insert_of_notMem (G.notMem_neighborFinset_self _),G.card_neighborFinset_eq_degree,
    sizeA,←Set.ncard_eq_toFinset_card'] at sz
  have := deg v
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3cdddb8a9d3b2c9c221d438f331480fbcab5d01f/reductions/arxiv-1810.06660.R1.H1.R1.H1.R1.lean (via LTS Wiki)
-- Credit: @ordinarybob
/-- The sharp elementary minimum-degree sufficient condition for a perfect
matching in an even graph follows from Tutte's component count. -/
lemma dense_matching {n h : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (order : n=2*h) (deg : ∀ v, h ≤ G.degree v) : ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  apply (SimpleGraph.tutte (G:=G)).mpr
  intro u vv
  let E := (⊤ : G.Subgraph).deleteVerts u
  let H := E.coe
  let s := u.ncard
  let O := H.oddComponents.toFinset
  let c := O.card
  have bad : s < c := by
    change u.ncard < H.oddComponents.ncard at vv
    change u.ncard < H.oddComponents.toFinset.card
    simpa only [←Set.ncard_eq_toFinset_card'] using vv
  have total : Fintype.card E.verts + s=n := by
    change Fintype.card ((⊤ : G.Subgraph).deleteVerts u).verts+u.ncard=n
    rw [Set.fintypeCard_eq_ncard,Subgraph.deleteVerts_verts,Subgraph.verts_top,show (Set.univ \ u)=uᶜ from by ext x; simp,Set.ncard_compl_add_ncard,Nat.card_fin]
  have sumsize : (∑ C ∈ O, C.supp.ncard) ≤ Fintype.card E.verts := by
    have inj : ∀ C ∈ O, ∀ D ∈ O, C≠D → Disjoint C.supp.toFinset D.supp.toFinset :=
      fun C _ D _ neq => Set.disjoint_toFinset.mpr (SimpleGraph.pairwise_disjoint_supp_connectedComponent _ neq)
    have cnt := Finset.card_biUnion (s:=O) (t:=fun C => C.supp.toFinset) inj
    have sz := Finset.card_le_univ (O.biUnion (fun C => C.supp.toFinset))
    rw [cnt] at sz;simpa only [←Set.ncard_eq_toFinset_card'] using sz
  have ctotal : c ≤ Fintype.card E.verts := by
    calc
      _ = ∑ _ ∈ O, 1 := by simp [c]
      _ ≤ ∑ C ∈ O,C.supp.ncard := sum_le_sum (fun C _ => ((Set.ncard_pos (Set.toFinite _)).mpr C.nonempty_supp))
      _ ≤ _ := sumsize
  have lt : s < h := by omega
  have avg : c*(h+1-s) ≤ ∑ C ∈ O,C.supp.ncard := by
    calc
      _ = ∑ _ ∈ O,(h+1-s) := by simp [c]
      _ ≤ _ := by
        apply sum_le_sum
        intro C _
        have v := component_size G deg u C
        change h+1 ≤ s+C.supp.ncard at v;omega
  have incr : s+2 ≤ c := by
    by_contra! no
    have ce : c=s+1 := by omega
    have parity := SimpleGraph.odd_ncard_oddComponents (G:=H)
    have eqC : H.oddComponents.ncard=c := Set.ncard_eq_toFinset_card' H.oddComponents
    rw [eqC,Nat.card_eq_fintype_card] at parity
    by_cases even : Even s
    · obtain ⟨a,ha⟩ := even
      have oddc : Odd c := ⟨a,by omega⟩
      obtain ⟨b,hb⟩ := parity.mp oddc;omega
    · obtain ⟨a,ha⟩ := Nat.not_even_iff_odd.mp even
      have oddw : Odd (Fintype.card E.verts) := ⟨h-a-1,by omega⟩
      obtain ⟨b,hb⟩ := parity.mpr oddw;omega
  let v := h-s
  have vs : s+v=h := by dsimp [v];omega
  have eq : h+1-s=v+1 := by omega
  have z := (Nat.mul_le_mul_right (v+1) incr).trans (eq ▸ avg.trans sumsize)
  nlinarith only [z,total,order,vs,Nat.zero_le (s*v)]

end HalfOrder

theorem OMA.solution : OMA.R_arxiv_1810_06660_R2_H1_R2.H2 := by
  intro n r G _ hn hd
  obtain ⟨M, hm⟩ := HalfOrder.dense_matching G hn hd
  have hu := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hm
  choose f hf using fun x ↦ (hu x).exists
  refine ⟨f, ?_, fun x ↦ M.spanningCoe_le (hf x)⟩
  intro x
  exact (hu (f x)).unique (hf (f x)) (hf x).symm

