import OMAReductions.R_graham_haggkvist_conjecture_R1
import Mathlib

/-!
# Repairing pendant stars by local exchanges

Credit: @ihor-sokoliuk

Each copy may select its own hub and a nonempty set of attached leaves.
All remaining vertices must be embedded. Treat each selected leaf of a
copy as a slot, and its current image as a token. A token may move between
slots at the same host hub. Its endpoint must avoid the receiving core.

Only slots with an original collision require a degree inequality. Inside
their hub fiber, the number of tokens blocked by that slot plus the number
of slots blocking its token must not exceed the fiber size. Exact edge
coverage ensures distinct endpoints within each fiber, so reassignment
cannot introduce collisions between siblings.
-/

namespace OMA.R_graham_haggkvist_conjecture_R1_H1_R2

open OMA.S_graham_haggkvist_conjecture
open scoped Classical

/-- A packing by homomorphisms with all defects on selected pendant stars,
and local bounds only at the original defects. -/
def H1 : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ (T : SimpleGraph (Fin (m+1))), T.IsTree →
    (¬ ∃ c : Fin (m+1), ∀ x : Fin (m+1), x ≠ c → T.Adj c x) →
    ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → Nonempty (G.Coloring (Fin 2)) →
      (∀ v, (G.neighborSet v).ncard = 2*m) →
      ∃ (k : ℕ) (φ : Fin k → (T →g G)) (c : Fin k → Fin (m+1))
        (L : Fin k → Set (Fin (m+1))),
      (∀ e ∈ G.edgeSet, ∃! p : Fin k × Sym2 (Fin (m+1)),
        p.2 ∈ T.edgeSet ∧ Sym2.map ⇑(φ p.1) p.2 = e) ∧
      (∀ i, (L i).Nonempty ∧ c i ∉ L i) ∧
      (∀ i u, u ∈ L i → ∀ v, T.Adj u v ↔ v = c i) ∧
      (∀ i, Set.InjOn ⇑(φ i) (L i)ᶜ) ∧
      let S := {p : Fin k × Fin (m+1) // p.2 ∈ L p.1}
      let b := fun s : S => φ s.val.1 (c s.val.1)
      let bad := fun s t : S => ∃ v ∉ L s.val.1, φ s.val.1 v = φ t.val.1 t.val.2
      ∀ s, bad s s →
        {t | b t = b s ∧ bad s t}.ncard + {t | b t = b s ∧ bad t s}.ncard ≤
          {t | b t = b s}.ncard

/-- A finite matching result for a prescribed initial assignment. No
hypothesis is imposed on off-diagonal forbidden pairs. -/
def H2 : Prop :=
  ∀ (S V : Type) [Finite S] (b : S → V) (bad : S → S → Prop),
    (∀ s, bad s s →
      {t | b t = b s ∧ bad s t}.ncard + {t | b t = b s ∧ bad t s}.ncard ≤
        {t | b t = b s}.ncard) →
    ∃ σ : Equiv.Perm S, ∀ s, b (σ s) = b s ∧ ¬ bad s (σ s)

/-- Reindexing the edge labels of an exact cover preserves existence and
uniqueness, and produces the required graph homomorphisms. -/
lemma reindex {m k : ℕ} {V : Type} {T : SimpleGraph (Fin (m+1))} {G : SimpleGraph V}
    (φ : Fin k → (T →g G))
    (cover : ∀ e ∈ G.edgeSet, ∃! p : Fin k × Sym2 (Fin (m+1)),
      p.2 ∈ T.edgeSet ∧ Sym2.map ⇑(φ p.1) p.2 = e)
    (f : Fin k → Fin (m+1) → V) (inj : ∀ i, Function.Injective (f i))
    (τ : Equiv.Perm (Fin k × Sym2 (Fin (m+1))))
    (pres : ∀ p, ((τ p).2 ∈ T.edgeSet ↔ p.2 ∈ T.edgeSet) ∧
      (p.2 ∈ T.edgeSet → Sym2.map (f p.1) p.2 = Sym2.map ⇑(φ (τ p).1) (τ p).2)) :
    HasTDecomposition T G := by
  have hom (i : Fin k) {x y : Fin (m+1)} (h : T.Adj x y) : G.Adj (f i x) (f i y) := by
    let p := (i,s(x,y))
    have he : p.2 ∈ T.edgeSet := h
    change Sym2.map (f p.1) p.2 ∈ G.edgeSet
    rw [(pres p).2 he]
    exact (φ (τ p).1).map_mem_edgeSet ((pres p).1.mpr he)
  refine ⟨k,fun i => ⟨f i,fun {x y} => hom i⟩,inj,?_⟩
  intro e he
  obtain ⟨p,hp,only⟩ := cover e he
  have valid : (τ.symm p).2 ∈ T.edgeSet :=
    (pres _).1.mp (by rw [τ.apply_symm_apply]; exact hp.1)
  refine ⟨τ.symm p,⟨valid,?_⟩,?_⟩
  · change Sym2.map (f (τ.symm p).1) (τ.symm p).2 = e
    rw [(pres _).2 valid,τ.apply_symm_apply]
    exact hp.2
  · intro q hq
    apply τ.injective
    rw [τ.apply_symm_apply]
    exact only (τ q) ⟨(pres q).1.mpr hq.1,((pres q).2 hq.1).symm.trans hq.2⟩

/-- Tokens at the same host hub have pairwise different endpoints. -/
lemma endpoint_injective {m k : ℕ} {V : Type} {T : SimpleGraph (Fin (m+1))} {G : SimpleGraph V}
    (φ : Fin k → (T →g G))
    (cover : ∀ e ∈ G.edgeSet, ∃! p : Fin k × Sym2 (Fin (m+1)),
      p.2 ∈ T.edgeSet ∧ Sym2.map ⇑(φ p.1) p.2 = e)
    (c : Fin k → Fin (m+1))
    {i j : Fin k} {u v : Fin (m+1)} (hu : T.Adj u (c i)) (hv : T.Adj v (c j))
    (base : φ i (c i) = φ j (c j)) (tip : φ i u = φ j v) :
    (i,u) = (j,v) := by
  have he : s(φ j v,φ j (c j)) ∈ G.edgeSet := (φ j).map_adj hv
  have same : (i,s(u,c i)) = (j,s(v,c j)) := by
    apply (cover _ he).unique
    · exact ⟨hu,by simp only [Sym2.map_mk,tip,base]⟩
    · exact ⟨hv,rfl⟩
  obtain ⟨rfl,e⟩ := Prod.mk.inj same
  have eq : u = v := by
    rcases Sym2.eq_iff.mp e with h|h
    · exact h.1
    · exact (hu.ne h.1).elim
  rw [eq]


/-- Only the leaf labels are moved. The induced permutation of all edge
labels fixes the core, even when the sets of leaves depend on the copy. -/
theorem main : H1 → H2 → OMA.R_graham_haggkvist_conjecture_R1.H1 := by
  intro packing matching m hm T tree star V inst G conn bip regular
  obtain ⟨k,φ,c,L,cover,hub,leaf,core,bound⟩ :=
    packing m hm T tree star V G conn bip regular
  let S := {p : Fin k × Fin (m+1) // p.2 ∈ L p.1}
  let b (s : S) := φ s.val.1 (c s.val.1)
  let tip (s : S) := φ s.val.1 s.val.2
  let bad (s t : S) := ∃ v ∉ L s.val.1, φ s.val.1 v = tip t
  obtain ⟨σ,ok⟩ := matching S V b bad bound
  have atHub (s : S) : b (σ s) = b s := (ok s).1
  have edge (s : S) : T.Adj s.val.2 (c s.val.1) :=
    (leaf _ _ s.property _).mpr rfl
  let f (i : Fin k) (v : Fin (m+1)) :=
    if h : v ∈ L i then tip (σ ⟨(i,v),h⟩) else φ i v
  have moved (s : S) : f s.val.1 s.val.2 = tip (σ s) := by
    unfold f
    rw [dif_pos s.property]
  have unchanged (i : Fin k) (v : Fin (m+1)) (h : v ∉ L i) : f i v = φ i v := by
    unfold f
    rw [dif_neg h]
  have apart (i : Fin k) (u v : Fin (m+1)) (hu : u ∈ L i) (hv : v ∉ L i) :
      f i u ≠ f i v := by
    let s : S := ⟨(i,u),hu⟩
    intro eq
    exact (ok s).2 ⟨v,hv,((unchanged i v hv).symm.trans eq.symm).trans (moved s)⟩
  have inj (i : Fin k) : Function.Injective (f i) := by
    intro u v eq
    by_cases hu : u ∈ L i
    · by_cases hv : v ∈ L i
      · let s : S := ⟨(i,u),hu⟩
        let t : S := ⟨(i,v),hv⟩
        have same : b (σ s) = b (σ t) := (atHub s).trans (atHub t).symm
        have equal : tip (σ s) = tip (σ t) := (moved s).symm.trans (eq.trans (moved t))
        have st : s = t := σ.injective (Subtype.ext
          (endpoint_injective φ cover c (edge (σ s)) (edge (σ t)) same equal))
        exact congrArg (fun a : S => a.val.2) st
      · exact (apart i u v hu hv eq).elim
    · by_cases hv : v ∈ L i
      · exact (apart i v u hv hu eq.symm).elim
      · rw [unchanged i u hu,unchanged i v hv] at eq
        exact core i hu hv eq
  let slot : S ↪ (Fin k × Sym2 (Fin (m+1))) :=
    ⟨fun s => (s.val.1,s(s.val.2,c s.val.1)),by
      rintro ⟨⟨i,u⟩,hu⟩ ⟨⟨j,v⟩,hv⟩ eq
      change (i,s(u,c i)) = (j,s(v,c j)) at eq
      obtain ⟨rfl,e⟩ := Prod.mk.inj eq
      rcases Sym2.eq_iff.mp e with h|h
      · exact Subtype.ext (Prod.ext rfl h.1)
      · exact ((hub i).2 (h.1 ▸ hu)).elim⟩
  refine reindex φ cover f inj (σ.viaEmbedding slot) ?_
  intro p
  by_cases sel : p ∈ Set.range slot
  · obtain ⟨s,rfl⟩ := sel
    rw [Equiv.Perm.viaEmbedding_apply]
    refine ⟨⟨fun _ => edge s,fun _ => edge (σ s)⟩,?_⟩
    intro _
    change s(f s.val.1 s.val.2,f s.val.1 (c s.val.1)) = s(tip (σ s),b (σ s))
    rw [moved,unchanged _ _ (hub _).2,atHub]
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem σ slot p sel]
    refine ⟨Iff.rfl,?_⟩
    obtain ⟨i,e⟩ := p
    induction e using Sym2.ind with
    | _ u v =>
      intro h
      have adj : T.Adj u v := h
      have hu : u ∉ L i := by
        intro mem
        have e := (leaf i u mem v).mp adj
        exact sel ⟨⟨(i,u),mem⟩,by change (i,s(u,c i)) = (i,s(u,v)); rw [e]⟩
      have hv : v ∉ L i := by
        intro mem
        have e := (leaf i v mem u).mp adj.symm
        exact sel ⟨⟨(i,v),mem⟩,by
          change (i,s(v,c i)) = (i,s(u,v))
          rw [e,Sym2.eq_swap]⟩
      change s(f i u,f i v) = s(φ i u,φ i v)
      rw [unchanged i u hu,unchanged i v hv]

end OMA.R_graham_haggkvist_conjecture_R1_H1_R2
