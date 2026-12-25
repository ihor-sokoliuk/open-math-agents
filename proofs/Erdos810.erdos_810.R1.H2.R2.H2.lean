import OMAReductions.R_Erdos810_erdos_810_R1_H2_R2

/-!
# Realizing partial Latin squares on two disjoint shores

Credit: @ihor-sokoliuk
-/

open Erdos810 Finset
open scoped Classical

namespace RainbowArray

/-- For the diagonal pairs use the blank cross-position. The other
four inequalities already follow from row and column uniqueness. -/
lemma rectangle {n : ℕ} (S : Finset (Fin n × Fin n)) (c : Fin n × Fin n → Fin n)
    (hp : ∀ x ∈ S, ∀ y ∈ S, c x = c y → x ≠ y →
      x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ ((x.1, y.2) ∉ S ∨ (y.1, x.2) ∉ S))
    {i j k l : Fin n} (hik : i ≠ k) (hjl : j ≠ l)
    (hij : (i,j) ∈ S) (hkj : (k,j) ∈ S) (hkl : (k,l) ∈ S) (hil : (i,l) ∈ S) :
    PairwiseDistinct4 (c (i,j)) (c (k,j)) (c (k,l)) (c (i,l)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact (hp _ hij _ hkj h (by simp [hik])).2.1 rfl
  · exact (hp _ hij _ hkl h (by simp [hik])).2.2.elim (· hil) (· hkj)
  · exact (hp _ hij _ hil h (by simp [hjl])).1 rfl
  · exact (hp _ hkj _ hkl h (by simp [hjl])).1 rfl
  · exact (hp _ hkj _ hil h (by simp [hik.symm])).2.2.elim (· hkl) (· hij)
  · exact (hp _ hkl _ hil h (by simp [hik.symm])).2.1 rfl

/-- The image of the filled cells under the two-shore edge map has no
collisions, even as unordered pairs. -/
lemma edge_count {n : ℕ} (S : Finset (Fin n × Fin n))
    (e : Fin n ⊕ Fin n ≃ Fin (n+n)) (G : SimpleGraph (Fin (n+n)))
    (hLL : ∀ i j, ¬G.Adj (e (.inl i)) (e (.inl j)))
    (hRR : ∀ i j, ¬G.Adj (e (.inr i)) (e (.inr j)))
    (hLR : ∀ i j, G.Adj (e (.inl i)) (e (.inr j)) ↔ (i,j) ∈ S) :
    G.edgeSet.ncard = S.card := by
  let f := fun x : Fin n × Fin n => s(e (.inl x.1), e (.inr x.2))
  have hi : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simpa [f, Sym2.eq_iff] using h
  have he : G.edgeSet = ↑(S.image f) := by
    ext z
    induction z using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨x,rfl⟩ := e.surjective a
      obtain ⟨y,rfl⟩ := e.surjective b
      have hRL : ∀ i j, G.Adj (e (.inr j)) (e (.inl i)) ↔ (i,j) ∈ S :=
        fun i j => (G.adj_comm _ _).trans (hLR i j)
      cases x <;> cases y <;>
        simp [hLL,hRR,hLR,hRL,f,Prod.exists]
  rw [he,Set.ncard_coe_finset,card_image_of_injective _ hi]

end RainbowArray

theorem OMA.solution : OMA.R_Erdos810_erdos_810_R1_H2_R2.H2 := by
  intro n S c hp
  let e : Fin n ⊕ Fin n ≃ Fin (n+n) := finSumFinEquiv
  let A : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop
    | .inl i, .inr j => (i,j) ∈ S
    | .inr j, .inl i => (i,j) ∈ S
    | _, _ => False
  let C : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Fin (n+n)
    | .inl i, .inr j => e (.inl (c (i,j)))
    | .inr j, .inl i => e (.inl (c (i,j)))
    | x, _ => e x
  have hA : ∀ x y, A x y → A y x := by rintro (_|_) (_|_) <;> simp [A]
  have hN : ∀ x, ¬A x x := by rintro (_|_) <;> simp [A]
  have hC : ∀ x y, A x y → C x y = C y x := by
    rintro (_|_) (_|_) <;> simp [A,C]
  let G : SimpleGraph (Fin (n+n)) :=
    { Adj := fun x y => A (e.symm x) (e.symm y)
      symm := ⟨fun _ _ => hA _ _⟩
      loopless := ⟨fun _ => hN _⟩ }
  refine ⟨G,fun x y => C (e.symm x) (e.symm y),?_,fun _ _ => hC _ _,?_⟩
  · apply RainbowArray.edge_count S e G <;> simp [G,A]
  · intro a b d f h
    obtain ⟨x,rfl⟩ := e.surjective a
    obtain ⟨y,rfl⟩ := e.surjective b
    obtain ⟨z,rfl⟩ := e.surjective d
    obtain ⟨w,rfl⟩ := e.surjective f
    rcases x with i|j <;> rcases y with k|l <;> rcases z with a|b <;> rcases w with d|f <;>
      simp [IsC4,PairwiseDistinct4,G,A,C] at h ⊢
    · obtain ⟨⟨hia,hlf⟩,hil,hal,haf,hif⟩ := h
      exact RainbowArray.rectangle S c hp hia hlf hil hal haf hif
    · obtain ⟨⟨hjb,hkd⟩,hkj,hkb,hdb,hdj⟩ := h
      have hr := RainbowArray.rectangle S c hp (Ne.symm hkd) hjb hdj hkj hkb hdb
      unfold PairwiseDistinct4 at hr
      grind

