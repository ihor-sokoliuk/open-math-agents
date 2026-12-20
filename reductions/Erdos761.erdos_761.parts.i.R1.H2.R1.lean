import OMAReductions.R_Erdos761_erdos_761_parts_i_R1
import Mathlib

/-!
# Hereditary bounds on monochromatic edges

Credit: @ihor-sokoliuk

If every orientation permits an acyclic j-coloring, then every induced
subgraph on a vertices has an ordinary assignment of j colors leaving at
most (2⌈log₂ j⌉ + 3)a monochromatic edges. Use independent edge directions
on the induced subgraph and extend them to the ambient graph. The counting
principle counts acyclic orientations via indegrees, with no girth bound.

This isolates the case where sparse monochromatic edge sets can be
achieved on every induced subgraph. It does not assume bounded degree or
a lower bound on the fractional chromatic number.
-/

namespace OMA.R_Erdos761_erdos_761_parts_i_R1_H2_R1

open Erdos761
open scoped Classical

/-- The unresolved regime. Every induced subgraph admits a color
assignment with a linear bound on monochromatic edges. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ w : ℕ, ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.CliqueFree w → (m : ℕ∞) ≤ G.chromaticNumber →
    (∀ (a : ℕ) (u : Fin a ↪ Fin n), ∃ c : Fin a → Fin (k-1),
      (Finset.univ.filter fun e : Fin a × Fin a =>
        e.1 < e.2 ∧ G.Adj (u e.1) (u e.2) ∧ c e.1 = c e.2).card ≤
          (2 * Nat.clog 2 (k-1) + 3) * a) →
    (k : ℕ∞) ≤ dichromaticNumber G

/-- An orientation counting principle. Each of at most j^a colors of
the orientation space specifies a fixed set of edges on which all its
orientations are acyclic. Some occurring color specifies few edges. -/
def H2 : Prop :=
  ∀ (a j : ℕ) (E : Type) [Fintype E] (x y : E → Fin a)
    (A : (Fin a → Fin j) → Finset E) (f : (E → Bool) → Fin a → Fin j),
    (∀ σ v, ¬ Relation.TransGen (fun p q => ∃ e ∈ A (f σ),
      (if σ e then x e else y e) = p ∧ (if σ e then y e else x e) = q) v v) →
    ∃ σ, (A (f σ)).card ≤ (2 * Nat.clog 2 j + 3) * a

/-- Prescribe arbitrary bits on ordered pairs of a vertex subset.
Only bits at strictly increasing pairs are used. -/
lemma extend_bits {a n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin a ↪ Fin n)
    (σ : Fin a × Fin a → Bool) :
    ∃ D : Digraph (Fin n), D.IsOrientation G ∧
      ∀ i j, i < j → G.Adj (u i) (u j) →
        D.Adj (u (if σ (i,j) then i else j)) (u (if σ (i,j) then j else i)) := by
  let R (x y : Fin n) := ∃ i j, i < j ∧
    u (if σ (i,j) then i else j) = x ∧ u (if σ (i,j) then j else i) = y
  have asymm (x y : Fin n) (h : R x y) : ¬ R y x := by
    obtain ⟨i,j,ij,rfl,rfl⟩ := h
    rintro ⟨k,l,kl,h₁,h₂⟩
    have e := u.injective h₁
    have d := u.injective h₂
    by_cases si : σ (i,j) = true <;> by_cases sk : σ (k,l) = true <;>
      simp only [si,sk,Bool.false_eq_true,if_true,if_false] at e d
    · omega
    · subst k; subst l; contradiction
    · subst k; subst l; contradiction
    · omega
  let D : Digraph (Fin n) := ⟨fun x y => G.Adj x y ∧ (R x y ∨ (¬R y x ∧ x < y))⟩
  refine ⟨D,⟨fun _ _ h => h.1,?_⟩,?_⟩
  · intro x y edge
    change (G.Adj x y ∧ (R x y ∨ (¬R y x ∧ x < y))) ↔
      ¬ (G.Adj y x ∧ (R y x ∨ (¬R x y ∧ y < x)))
    have back := edge.symm
    by_cases forward : R x y
    · simp [edge,back,forward,asymm x y forward]
    by_cases reverse : R y x
    · simp [edge,back,forward,reverse]
    simp only [edge,back,forward,reverse,false_or,not_false_eq_true,true_and]
    have ne := edge.ne
    omega
  · intro i j lt adj
    refine ⟨?_,Or.inl ⟨i,j,lt,rfl,rfl⟩⟩
    split
    · exact adj
    · exact adj.symm

lemma more_colors {n i j : ℕ} {G : SimpleGraph (Fin n)} (le : i ≤ j)
    (h : Dicolorable G i) : Dicolorable G j := by
  intro D hd
  obtain ⟨c,hc⟩ := h D hd
  refine ⟨fun v => Fin.castLE le (c v),?_⟩
  intro t v walk
  have lift {x y} (r : Relation.TransGen (fun p q =>
      Fin.castLE le (c p) = t ∧ Fin.castLE le (c q) = t ∧ D.Adj p q) x y) :
      c x = c y ∧ Relation.TransGen
        (fun p q => c p = c x ∧ c q = c x ∧ D.Adj p q) x y := by
    have eq {p q : Fin n} (hp : Fin.castLE le (c p) = t) (hq : Fin.castLE le (c q) = t) :
        c p = c q := Fin.ext (congrArg (fun z : Fin j => z.val) (hp.trans hq.symm))
    induction r with
    | single e =>
      have he := eq e.1 e.2.1
      exact ⟨he,.single ⟨rfl,he.symm,e.2.2⟩⟩
    | tail _ e ih =>
      have he := ih.1.trans (eq e.1 e.2.1)
      exact ⟨he,ih.2.tail ⟨ih.1.symm,he.symm,e.2.2⟩⟩
  exact hc (c v) v (lift walk).2

/-- Transport arbitrary directions and acyclic colorings between the
ambient graph and the chosen vertex subset. -/
lemma sparse_of_dicolorable (count : H2) {n j : ℕ} (G : SimpleGraph (Fin n))
    (h : Dicolorable G j) (a : ℕ) (u : Fin a ↪ Fin n) :
    ∃ c : Fin a → Fin j,
      (Finset.univ.filter fun e : Fin a × Fin a =>
        e.1 < e.2 ∧ G.Adj (u e.1) (u e.2) ∧ c e.1 = c e.2).card ≤
          (2 * Nat.clog 2 j + 3) * a := by
  let E := Fin a × Fin a
  let A (c : Fin a → Fin j) := Finset.univ.filter fun e : E =>
    e.1 < e.2 ∧ G.Adj (u e.1) (u e.2) ∧ c e.1 = c e.2
  choose D hd bits using extend_bits G u
  choose c hc using fun σ => h (D σ) (hd σ)
  let f (σ : E → Bool) (i : Fin a) := c σ (u i)
  suffices ok : ∀ σ v, ¬ Relation.TransGen (fun p q => ∃ e ∈ A (f σ),
      (if σ e then e.1 else e.2) = p ∧ (if σ e then e.2 else e.1) = q) v v by
    obtain ⟨σ,small⟩ := count a j E Prod.fst Prod.snd A f ok
    exact ⟨f σ,small⟩
  intro σ v cycle
  have arc {x y : Fin a} (w : ∃ e ∈ A (f σ),
      (if σ e then e.1 else e.2) = x ∧ (if σ e then e.2 else e.1) = y) :
      f σ x = f σ y ∧ (D σ).Adj (u x) (u y) := by
    obtain ⟨⟨i,l⟩,hmem,rfl,rfl⟩ := w
    obtain ⟨lt,edge,eq⟩ := (Finset.mem_filter.mp hmem).2
    refine ⟨?_,bits σ i l lt edge⟩
    split
    · exact eq
    · exact eq.symm
  have lift {x y : Fin a} (w : Relation.TransGen (fun p q => ∃ e ∈ A (f σ),
      (if σ e then e.1 else e.2) = p ∧ (if σ e then e.2 else e.1) = q) x y) :
      f σ x = f σ y ∧ Relation.TransGen
        (fun p q => c σ p = f σ x ∧ c σ q = f σ x ∧ (D σ).Adj p q) (u x) (u y) := by
    induction w with
    | single e =>
      obtain ⟨eq,ed⟩ := arc e
      exact ⟨eq,.single ⟨rfl,eq.symm,ed⟩⟩
    | tail _ e ih =>
      obtain ⟨eq,ed⟩ := arc e
      have same := ih.1.trans eq
      exact ⟨same,ih.2.tail ⟨ih.1.symm,same.symm,ed⟩⟩
  exact hc σ (f σ v) (u v) (lift cycle).2

theorem main : H1 → H2 → OMA.R_Erdos761_erdos_761_parts_i_R1.H2 := by
  intro sparse count k hk w
  obtain ⟨m,hm⟩ := sparse k hk w
  refine ⟨m,?_⟩
  intro n G free large
  apply le_iInf₂
  intro j hj
  by_cases kl : k ≤ j
  · exact_mod_cast kl
  · have up := more_colors (show j ≤ k-1 by omega) hj
    exact (hm n G free large (sparse_of_dicolorable count G up)).trans
      (dichromaticNumber_le hj)

end OMA.R_Erdos761_erdos_761_parts_i_R1_H2_R1
