import OMAReductions.R_opg_strong_edge_colouring_conjecture_R1_H2_R2

/-!
# Two-color components in a critical edge conflict graph

The parity palette and both structural hypotheses follow @Eloitor's
R1.H2.R2. The edge-conflict relation follows @lzvxck's statement.
-/
namespace OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R2_H2_R1
open OMA.S_opg_strong_edge_colouring_conjecture SimpleGraph
open scoped Sym2

/-- Find a deletion colouring with a pair of colours whose neighbour
sets are separated in the two-colour subgraph. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
  5 ≤ G.maxDegree →
  let d := G.maxDegree
  let m := if Even d then 5*d^2/4 else (5*d^2+1-2*d)/4
  (∀ A B : Set V, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) →
    G.IsClique (A ∪ B)ᶜ → (A ∩ G.support).Nonempty → (B ∩ G.support).Nonempty → False) →
  (∃ T : Finset (Sym2 V), T ⊆ G.edgeFinset ∧
    (∀ v ∈ G.support, ∃ w, s(v,w) ∈ T) ∧ ∀ v w, s(v,w) ∈ T →
    m ≤ (T ∩ (((G.neighborFinset v).erase w ∪ (G.neighborFinset w).erase v).biUnion
      (fun y => G.incidenceFinset y))).card) →
  let A := G.edgeSet
  let R (e f : A) := e ≠ f ∧ ∃ x ∈ (e:Sym2 V), ∃ y ∈ (f:Sym2 V), x=y ∨ G.Adj x y
  let P (K : Finset A) (c : A → Fin m) := ∀ x ∈ K, ∀ y ∈ K, R x y → c x ≠ c y
  ∀ K : Finset A, K.Nonempty → (∀ e ∈ K, ∃ c, P (K.erase e) c) →
    ∃ e ∈ K, ∃ c, P (K.erase e) c ∧ ∃ a b : Fin m, a ≠ b ∧
      let L := K.erase e
      let T x := x ∈ L ∧ (c x=a ∨ c x=b)
      ¬ ∃ x ∈ L, ∃ y ∈ L, R e x ∧ R e y ∧ c x=a ∧ c y=b ∧
        Relation.ReflTransGen (fun u v => R u v ∧ T u ∧ T v) x y

/-- For any symmetric loop-free conflict relation, disconnected colour
sets in such deletion colourings suffice to colour the whole graph. -/
def H2 : Prop := ∀ (A : Type) [Fintype A] [DecidableEq A] (R : A → A → Prop)
    (m : ℕ), 0 < m → (∀ ⦃x y⦄, R x y → R y x) → (∀ x, ¬ R x x) →
  (let P (K : Finset A) (c : A → Fin m) := ∀ x ∈ K, ∀ y ∈ K, R x y → c x ≠ c y
  ∀ K : Finset A, K.Nonempty → (∀ e ∈ K, ∃ c, P (K.erase e) c) →
    ∃ e ∈ K, ∃ c, P (K.erase e) c ∧ ∃ a b : Fin m, a ≠ b ∧
      let L := K.erase e
      let T x := x ∈ L ∧ (c x=a ∨ c x=b)
      ¬ ∃ x ∈ L, ∃ y ∈ L, R e x ∧ R e y ∧ c x=a ∧ c y=b ∧
        Relation.ReflTransGen (fun u v => R u v ∧ T u ∧ T v) x y) → ∃ c : A → Fin m, ∀ x y, R x y → c x ≠ c y

theorem main : H1 → H2 → OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R2.H2 := by
  intro cut transfer V _ _ G _ hd
  dsimp only
  intro hclique hcore
  classical
  let d := G.maxDegree
  let m := if Even d then 5*d^2/4 else (5*d^2+1-2*d)/4
  let R (e f : G.edgeSet) := e ≠ f ∧ ∃ x ∈ (e:Sym2 V), ∃ y ∈ (f:Sym2 V), x=y ∨ G.Adj x y
  have hm : 0 < m := by
    have dmin : 5 ≤ d := hd
    have bound := Nat.mul_le_mul_right d dmin
    dsimp [m]
    split_ifs <;> simp only [pow_two] <;> omega
  have sym : (∀ ⦃x y⦄, R x y → R y x) := by
    rintro e f ⟨hef,x,hx,y,hy,hedge⟩
    exact ⟨hef.symm,y,hy,x,hx,hedge.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
  obtain ⟨c,hc⟩ := transfer G.edgeSet R m hm sym (fun _ h => h.1 rfl) (cut V G hd hclique hcore)
  refine ⟨c,fun e f hef he x hx y hy => ⟨?_,?_⟩⟩
  · exact fun h => hc e f ⟨hef,x,hx,y,hy,Or.inl h⟩ he
  · exact fun h => hc e f ⟨hef,x,hx,y,hy,Or.inr h⟩ he

end OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R2_H2_R1
