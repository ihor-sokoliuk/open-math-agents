import OMAReductions.R_wp_journal_of_combinatorial_theory_R2_H1_R1

/-!
# Countably many labeled copies of a family of free graphs

The vertices are triples consisting of a family index, a vertex of that
member and a natural number. Edges preserve both the index and the number.
Consequently an ordinary copy of a connected forbidden graph would be
contained in one copy of one member.
-/
-- Credit: @ihor-sokoliuk

open SimpleGraph OMA.S_wp_journal_of_combinatorial_theory

theorem OMA.constant_on_connected {W B : Type} {H : SimpleGraph W}
    (hc : H.Connected) (p : W → B) (hp : ∀ u v, H.Adj u v → p u = p v) :
    ∀ u v, p u = p v := by
  have hw {u v : W} (w : H.Walk u v) : p u = p v := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hp _ _ h).trans ih
  exact fun u v => hw (hc u v).some

theorem OMA.solution : OMA.R_wp_journal_of_combinatorial_theory_R2_H1_R1.H2 := by
  intro C hC I V G hI hm
  classical
  have hv : ∀ i, Countable (V i) := fun i => (hm i).1
  let X := (Σ i, V i) × ℕ
  let inc (i : I) (n : ℕ) (v : V i) : X := (⟨i, v⟩, n)
  let label (x : X) := (x.1.1, x.2)
  have hi (i : I) (n : ℕ) : Function.Injective (inc i n) := by
    intro u v h
    exact sigma_mk_injective (congrArg Prod.fst h)
  let U : SimpleGraph X := {
    Adj := fun x y => ∃ i n u v, x = inc i n u ∧ y = inc i n v ∧ (G i).Adj u v
    symm := ⟨by
      rintro x y ⟨i, n, u, v, hx, hy, h⟩
      exact ⟨i, n, v, u, hy, hx, h.symm⟩⟩
    loopless := ⟨by
      rintro x ⟨i, n, u, v, hx, hy, h⟩
      exact h.ne (hi i n (hx.symm.trans hy))⟩ }
  have hedge (i : I) (n : ℕ) (u v : V i) :
      U.Adj (inc i n u) (inc i n v) ↔ (G i).Adj u v := by
    constructor
    · rintro ⟨j, m, w, z, hw, hz, h⟩
      have hij : i = j := congrArg (fun x : X => x.1.1) hw
      have hnm : n = m := congrArg Prod.snd hw
      subst j m
      rw [hi i n hw, hi i n hz]
      exact h
    · exact fun h => ⟨i, n, u, v, rfl, rfl, h⟩
  have hl (x y : X) (h : U.Adj x y) : label x = label y := by
    obtain ⟨i, n, u, v, rfl, rfl, _⟩ := h
    rfl
  refine ⟨X, U, Prod.snd, ?_, ?_,
    fun x y h => congrArg (fun z : I × ℕ => z.2) (hl x y h), ?_⟩
  · unfold X
    infer_instance
  · rintro c hc ⟨f, hf⟩
    have hconn := hC c hc
    obtain ⟨w⟩ := hconn.nonempty
    let i := (f w).1.1
    let n := (f w).2
    have hfix := OMA.constant_on_connected hconn (fun v => label (f v))
      (fun _ _ h => hl _ _ (f.map_rel h))
    have hex (v : Fin c.1) : ∃ u : V i, f v = inc i n u := by
      have he : label (f v) = (i, n) := hfix v w
      generalize f v = y at he ⊢
      obtain ⟨⟨j, u⟩, m⟩ := y
      have hji : j = i := congrArg Prod.fst he
      have hmn : m = n := congrArg Prod.snd he
      subst j m
      exact ⟨u, rfl⟩
    choose g hg using hex
    let k : decodeGraph c →g G i := {
      toFun := g
      map_rel' := by
        intro u v h
        apply (hedge i n (g u) (g v)).mp
        rw [← hg u, ← hg v]
        exact f.map_rel h }
    apply (hm i).2 c hc
    refine ⟨k, ?_⟩
    intro u v h
    apply hf
    change g u = g v at h
    rw [hg u, hg v, h]
  · intro i n
    exact ⟨{ toFun := inc i n, inj' := hi i n, map_rel_iff' := hedge i n _ _ },
      fun _ => rfl⟩

