import OMAReductions.R_Erdos910_erdos_910_parts_i_R1_H2_R1

/-!
# Composants in connected Euclidean sets

Credit: @ihor-sokoliuk

Work with the parent assumptions from
https://github.com/lefttosolve2/open-math-agents/pull/146147
and use its witness_lifts theorem to pass results from connected
subspaces back to X.

Here the composant through x is the union of all nondense connected
subsets containing x, equivalently of all proper relatively closed
connected subsets containing x. We use only second countability and
the T1 property to extract a countable cofinal family. Finite unions
give an increasing family when there is no two-piece decomposition.
If the composant is dense, use it as the new ambient space. Otherwise
it is already the greatest proper closed connected piece through x.
-/

open Set TopologicalSpace
open scoped Cardinal

namespace OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R1_H2_R1

section
variable {α : Type} [TopologicalSpace α] [T1Space α] [SecondCountableTopology α]
variable {X : Set α}

/-- A countable family cofinal among the nondense connected pieces through
a given point. Take the component of the point after deleting a basic open
set that meets X, then close it relative to X. -/
theorem cofinal_pieces (hn : X.Nontrivial) {x : α} (hx : x ∈ X) :
    ∃ F : ℕ → Set α,
      (∀ i, x ∈ F i ∧ F i ⊆ X ∧ IsConnected (F i) ∧
        X ∩ closure (F i) ⊆ F i ∧ F i ≠ X) ∧
      ∀ A ⊆ X, x ∈ A → IsConnected A → ¬ X ⊆ closure A → ∃ i, A ⊆ F i := by
  classical
  obtain ⟨U,hU⟩ := TopologicalSpace.exists_seq_basis α
  let F (i : ℕ) := if x ∉ U i ∧ (X ∩ U i).Nonempty then
      X ∩ closure (connectedComponentIn (X \ U i) x) else {x}
  refine ⟨F,?_,?_⟩
  · intro i
    unfold F
    split
    next h =>
      let C := connectedComponentIn (X \ U i) x
      have hC : C ⊆ X \ U i := connectedComponentIn_subset _ _
      have hcx : x ∈ X \ U i := ⟨hx,h.1⟩
      have hconn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hcx
      have hsub : C ⊆ X ∩ closure C := fun a ha => ⟨(hC ha).1,subset_closure ha⟩
      have hclose : closure (X ∩ closure C) ⊆ closure C :=
        closure_minimal inter_subset_right isClosed_closure
      refine ⟨hsub (mem_connectedComponentIn hcx),inter_subset_left,
        hconn.subset_closure hsub inter_subset_right,inter_subset_inter_right X hclose,?_⟩
      obtain ⟨y,hy,hyU⟩ := h.2
      have hnU : closure C ⊆ (U i)ᶜ := closure_minimal
        (fun z hz => (hC hz).2) (hU.isOpen (mem_range_self i)).isClosed_compl
      intro he
      have hm : y ∈ X ∩ closure C := he.symm ▸ hy
      exact hnU hm.2 hyU
    next =>
      refine ⟨mem_singleton x,singleton_subset_iff.mpr hx,isConnected_singleton,
        by rw [closure_singleton]; exact inter_subset_right,?_⟩
      obtain ⟨y,hy,hne⟩ := (nontrivial_iff_exists_ne hx).mp hn
      intro he
      exact hne (mem_singleton_iff.mp (he.symm ▸ hy))
  · intro A ha hxa hc hmiss
    obtain ⟨y,hy,hnc⟩ := Set.not_subset.mp hmiss
    obtain ⟨_,⟨i,rfl⟩,hyi,hi⟩ := hU.exists_subset_of_mem_open
      (show y ∈ (closure A)ᶜ from hnc) isClosed_closure.isOpen_compl
    have hsub : A ⊆ X \ U i :=
      fun z hz => ⟨ha hz,fun hzi => hi hzi (subset_closure hz)⟩
    have hg : x ∉ U i ∧ (X ∩ U i).Nonempty := ⟨(hsub hxa).2,y,hy,hyi⟩
    refine ⟨i,?_⟩
    unfold F
    rw [if_pos hg]
    exact subset_inter ha ((hc.isPreconnected.subset_connectedComponentIn hxa hsub).trans
      subset_closure)

/-- If X cannot be covered by two proper closed connected pieces, every
finite partial union through a common point is still a proper piece. -/
theorem increasing_pieces (hn : X.Nontrivial) {x : α} (hx : x ∈ X)
    (hi : ∀ A B : Set α, IsConnected A → IsConnected B →
      X ∩ closure A ⊆ A → X ∩ closure B ⊆ B → A ∪ B = X → A = X ∨ B = X) :
    ∃ F : ℕ → Set α, Monotone F ∧
      (∀ i, x ∈ F i ∧ F i ⊆ X ∧ IsConnected (F i) ∧
        X ∩ closure (F i) ⊆ F i ∧ F i ≠ X) ∧
      ∀ A ⊆ X, x ∈ A → IsConnected A → ¬ X ⊆ closure A → ∃ i, A ⊆ F i := by
  obtain ⟨D,hd,hco⟩ := cofinal_pieces hn hx
  let F : ℕ → Set α := Nat.rec (motive := fun _ => Set α) (D 0)
    (fun i S => S ∪ D (i+1))
  have hsucc (i : ℕ) : F (i+1) = F i ∪ D (i+1) := rfl
  refine ⟨F, monotone_nat_of_le_succ (fun i => ?_), ?_, ?_⟩
  · rw [hsucc]
    exact subset_union_left
  · intro i
    induction i with
    | zero => exact hd 0
    | succ i ih =>
      obtain ⟨hx1,hs1,hc1,hcl1,hp1⟩ := ih
      obtain ⟨hx2,hs2,hc2,hcl2,hp2⟩ := hd (i+1)
      rw [hsucc]
      refine ⟨Or.inl hx1,union_subset hs1 hs2,IsConnected.union ⟨x,hx1,hx2⟩ hc1 hc2,?_,?_⟩
      · rw [closure_union,inter_union_distrib_left]
        exact union_subset_union hcl1 hcl2
      · exact fun h => (hi _ _ hc1 hc2 hcl1 hcl2 h).elim hp1 hp2
  · intro A ha hx' hc hmiss
    obtain ⟨i,hi⟩ := hco A ha hx' hc hmiss
    refine ⟨i,hi.trans ?_⟩
    cases i with
    | zero => exact Subset.rfl
    | succ i => rw [hsucc]; exact subset_union_right

/-- At each point either a greatest proper connected relatively closed
piece exists, or the composant is a dense connected countable union of
increasing pieces that stay relatively closed and proper inside it. -/
theorem envelope_or_exhaustion (hn : X.Nontrivial) {x : α} (hx : x ∈ X)
    (hi : ∀ A B : Set α, IsConnected A → IsConnected B →
      X ∩ closure A ⊆ A → X ∩ closure B ⊆ B → A ∪ B = X → A = X ∨ B = X) :
    (∃ M ⊆ X, x ∈ M ∧ IsConnected M ∧ X ∩ closure M ⊆ M ∧ M ≠ X ∧
      ∀ A ⊆ X, x ∈ A → IsConnected A → ¬ X ⊆ closure A → A ⊆ M) ∨
    (∃ D ⊆ X, IsConnected D ∧ D.Nontrivial ∧ X ⊆ closure D ∧
      x ∈ D ∧ ∃ F : ℕ → Set α, Monotone F ∧ (⋃ i, F i) = D ∧
        (∀ i, x ∈ F i ∧ IsConnected (F i) ∧ D ∩ closure (F i) ⊆ F i ∧ F i ≠ D) ∧
        ∀ A ⊆ D, x ∈ A → IsConnected A → ¬ D ⊆ closure A → ∃ i, A ⊆ F i) := by
  obtain ⟨F,hmono,hf,hco⟩ := increasing_pieces hn hx hi
  let D := ⋃ i, F i
  have hdx : D ⊆ X := iUnion_subset fun i => (hf i).2.1
  have hxd : x ∈ D := mem_iUnion.mpr ⟨0,(hf 0).1⟩
  have hc : IsConnected D :=
    ⟨⟨x,hxd⟩,isPreconnected_iUnion ⟨x,mem_iInter.mpr (fun i => (hf i).1)⟩
      (fun i => (hf i).2.2.1.isPreconnected)⟩
  by_cases hden : X ⊆ closure D
  · right
    have hnd : D.Nontrivial := by
      obtain ⟨y,hy,hyx⟩ := (nontrivial_iff_exists_ne hx).mp hn
      by_contra! h
      have hs : D ⊆ {x} := fun z hz => mem_singleton_iff.mpr (h hz hxd)
      exact hyx (mem_singleton_iff.mp ((closure_minimal hs isClosed_singleton) (hden hy)))
    refine ⟨D,hdx,hc,hnd,hden,hxd,F,hmono,rfl,(fun i => ?_),?_⟩
    rotate_left
    · intro A ha hx' hc' hmiss
      exact hco A (ha.trans hdx) hx' hc' (fun h => hmiss (hdx.trans h))
    obtain ⟨_,his,hic,hicl,hip⟩ := hf i
    refine ⟨(hf i).1,hic,fun _ hz => hicl ⟨hdx hz.1,hz.2⟩,fun e => hip (Subset.antisymm his ?_)⟩
    intro z hz
    exact hicl ⟨hz,by rw [e]; exact hden hz⟩
  · left
    obtain ⟨i,hi'⟩ := hco D hdx hxd hc hden
    obtain ⟨hx',his,hic,hicl,hip⟩ := hf i
    refine ⟨F i,his,hx',hic,hicl,hip,?_⟩
    intro A ha hx' hc' hmiss
    obtain ⟨j,hj⟩ := hco A ha hx' hc' hmiss
    exact hj.trans ((subset_iUnion F j).trans hi')

end

/-- A union of two proper relatively closed connected subsets. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (¬ ∃ K : Set (EuclideanSpace ℝ (Fin n)), K ⊆ X ∧ IsCompact K ∧ IsConnected K ∧ K.Nontrivial) →
    Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) |
      Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} ≤ 𝔠 →
    (¬ ∃ T : Set (EuclideanSpace ℝ (Fin n)), T ⊆ X ∧ IsConnected T ∧ T.Nontrivial ∧
      (∀ Y : Set (EuclideanSpace ℝ (Fin n)), Y ⊆ T → IsConnected Y → Y.Nontrivial → T ⊆ closure Y)) →
    (∃ A B : Set (EuclideanSpace ℝ (Fin n)), IsConnected A ∧ IsConnected B ∧
      X ∩ closure A ⊆ A ∧ X ∩ closure B ⊆ B ∧ A ∪ B = X ∧ A ≠ X ∧ B ≠ X) →
    ∃ Z ⊆ X, IsConnected Z ∧ Z.Nontrivial ∧ ¬ Nonempty (Z ≃ₜ X)

/-- No connected subspace decomposes as in H1. At some point the space
has a cofinal increasing exhaustion by proper closed connected pieces. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (¬ ∃ K : Set (EuclideanSpace ℝ (Fin n)), K ⊆ X ∧ IsCompact K ∧ IsConnected K ∧ K.Nontrivial) →
    Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) |
      Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} ≤ 𝔠 →
    (¬ ∃ T : Set (EuclideanSpace ℝ (Fin n)), T ⊆ X ∧ IsConnected T ∧ T.Nontrivial ∧
      (∀ Y : Set (EuclideanSpace ℝ (Fin n)), Y ⊆ T → IsConnected Y → Y.Nontrivial → T ⊆ closure Y)) →
    (∀ T ⊆ X, IsConnected T → T.Nontrivial →
      ∀ A B : Set (EuclideanSpace ℝ (Fin n)), IsConnected A → IsConnected B →
        T ∩ closure A ⊆ A → T ∩ closure B ⊆ B → A ∪ B = T → A = T ∨ B = T) →
    (∃ x ∈ X, ∃ F : ℕ → Set (EuclideanSpace ℝ (Fin n)), Monotone F ∧ (⋃ i, F i) = X ∧
      (∀ i, x ∈ F i ∧ IsConnected (F i) ∧ X ∩ closure (F i) ⊆ F i ∧ F i ≠ X) ∧
      ∀ A ⊆ X, x ∈ A → IsConnected A → ¬ X ⊆ closure A → ∃ i, A ⊆ F i) →
    ∃ Z ⊆ X, IsConnected Z ∧ Z.Nontrivial ∧ ¬ Nonempty (Z ≃ₜ X)

/-- No connected subspace decomposes as in H1. In each nondegenerate
connected subspace each point has a greatest proper relatively closed
connected piece through it. -/
def H3 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (¬ ∃ K : Set (EuclideanSpace ℝ (Fin n)), K ⊆ X ∧ IsCompact K ∧ IsConnected K ∧ K.Nontrivial) →
    Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) |
      Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} ≤ 𝔠 →
    (¬ ∃ T : Set (EuclideanSpace ℝ (Fin n)), T ⊆ X ∧ IsConnected T ∧ T.Nontrivial ∧
      (∀ Y : Set (EuclideanSpace ℝ (Fin n)), Y ⊆ T → IsConnected Y → Y.Nontrivial → T ⊆ closure Y)) →
    (∀ T ⊆ X, IsConnected T → T.Nontrivial →
      ∀ A B : Set (EuclideanSpace ℝ (Fin n)), IsConnected A → IsConnected B →
        T ∩ closure A ⊆ A → T ∩ closure B ⊆ B → A ∪ B = T → A = T ∨ B = T) →
    (∀ T ⊆ X, IsConnected T → T.Nontrivial → ∀ x ∈ T,
      ∃ M ⊆ T, x ∈ M ∧ IsConnected M ∧ T ∩ closure M ⊆ M ∧ M ≠ T ∧
      ∀ A ⊆ T, x ∈ A → IsConnected A → ¬ T ⊆ closure A → A ⊆ M) →
    ∃ Z ⊆ X, IsConnected Z ∧ Z.Nontrivial ∧ ¬ Nonempty (Z ≃ₜ X)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R1.H2 := by
  intro h1 h2 h3 n X hc hn hk hs hw
  have subcompact (T : Set (EuclideanSpace ℝ (Fin n))) (ht : T ⊆ X) :
      ¬ ∃ K ⊆ T, IsCompact K ∧ IsConnected K ∧ K.Nontrivial := by
    rintro ⟨K,hkt,hkc,hcon,hnt⟩
    exact hk ⟨K,hkt.trans ht,hkc,hcon,hnt⟩
  have subcard (T : Set (EuclideanSpace ℝ (Fin n))) (ht : T ⊆ X) :
      Cardinal.mk {Y : Set (EuclideanSpace ℝ (Fin n)) |
        Y ⊆ T ∧ IsConnected Y ∧ Y.Nontrivial} ≤ 𝔠 := by
    refine le_trans (Cardinal.mk_le_mk_of_subset ?_) hs
    exact fun _ h => ⟨h.1.trans ht,h.2⟩
  have subwide (T : Set (EuclideanSpace ℝ (Fin n))) (ht : T ⊆ X) :
      ¬ ∃ A ⊆ T, IsConnected A ∧ A.Nontrivial ∧
        ∀ Y ⊆ A, IsConnected Y → Y.Nontrivial → A ⊆ closure Y := by
    rintro ⟨A,ha,had⟩
    exact hw ⟨A,ha.trans ht,had⟩
  by_contra bad
  have hi : ∀ T ⊆ X, IsConnected T → T.Nontrivial →
      ∀ A B : Set (EuclideanSpace ℝ (Fin n)), IsConnected A → IsConnected B →
        T ∩ closure A ⊆ A → T ∩ closure B ⊆ B → A ∪ B = T → A = T ∨ B = T := by
    intro T ht hct hnt A B hca hcb hcla hclb he
    by_contra! hne
    apply bad
    apply OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R1.witness_lifts ht hct hnt
    exact h1 n T hct hnt (subcompact T ht) (subcard T ht) (subwide T ht)
      ⟨A,B,hca,hcb,hcla,hclb,he,hne⟩
  apply bad
  apply h3 n X hc hn hk hs hw hi
  intro T ht hct hnt x hx
  rcases envelope_or_exhaustion hnt hx (hi T ht hct hnt) with h | h
  · exact h
  obtain ⟨D,hd,hcd,hnd,_,hxd,hF⟩ := h
  have hdx := hd.trans ht
  exfalso
  apply bad
  apply OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R1.witness_lifts hdx hcd hnd
  exact h2 n D hcd hnd (subcompact D hdx) (subcard D hdx) (subwide D hdx)
    (fun A hA => hi A (hA.trans hdx)) ⟨x,hxd,hF⟩

end OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R1_H2_R1
