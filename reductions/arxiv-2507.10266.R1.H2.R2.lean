import OMAReductions.R_arxiv_2507_10266_R1

-- Reduction arxiv-2507.10266.R1.H2.R2 of the discharged pivot case.
-- Credit: @ihor-sokoliuk
-- Uses next_ne_self and outDegree_eq_card_filter from
-- https://github.com/lefttosolve2/open-math-agents/pull/162760

/-! Small induced sets can be coloured by merging disjoint pairs
missing an arc. In a minimal obstruction, every deletion colouring
gives a family of directed cycles meeting only at the deleted root.
All but at most one colour have a unique outgoing neighbour there. -/

namespace OMA.R_arxiv_2507_10266_R1_H2_R2

open OMA.S_arxiv_2507_10266
open scoped Classical

/-- Small-set lemma with the exact two forbidden configurations. -/
def H1 : Prop :=
  ∀ (n Δ : ℕ) (D : Digraph n), 2 ≤ Δ →
    (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
    (∀ (e : Fin (Δ - 2) ↪ Fin n) (t : Fin 3 ↪ Fin n),
      IsBiclique D e → ¬ ∀ i j, e i ≠ t j ∧ D (e i) (t j) ∧ D (t j) (e i)) →
    ∀ S : Finset (Fin n), S.card ≤ Δ + 1 →
      ∃ f : Fin n → Fin (Δ-1), ∀ m : ℕ, 2 ≤ m → ∀ e : Fin m ↪ Fin n,
        IsCycle D e → (∀ i, e i ∈ S) → ∃ i j, f (e i) ≠ f (e j)

/-- Exclude a large set on which every deletion is colourable and
every such colouring forces a rooted cycle of each colour. -/
def H2 : Prop := ∀ (n Δ : ℕ) (D : Digraph n),
    (∀ v, ¬ D v v) →
    9 ≤ Δ →
    Δ + 1 ≤ n →
    (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
    (∀ (e : Fin (Δ - 2) ↪ Fin n) (t : Fin 3 ↪ Fin n),
      IsBiclique D e → ¬ ∀ i j, e i ≠ t j ∧ D (e i) (t j) ∧ D (t j) (e i)) →
    (∀ u w, Relation.ReflTransGen D u w) →
    (∀ v, Δ - 1 ≤ outDegree D v ∧ outDegree D v ≤ Δ ∧ Δ - 1 ≤ inDegree D v) →
    (∀ v, inDegree D v = Δ - 1 → outDegree D v = Δ →
      ∀ x y, D x v → D y v → x ≠ y → D x y) →
    (∃ v₀, inDegree D v₀ = Δ - 1 ∧ outDegree D v₀ = Δ ∧
      (∃ u₀, D u₀ v₀ ∧ ¬ D v₀ u₀) ∧
      (∀ u, D u v₀ → ¬ D v₀ u → inDegree D u ≤ 2 * Δ - 4)) →
    ¬ ∃ S : Finset (Fin n), Δ+2 ≤ S.card ∧ ∀ v ∈ S,
      let good := fun f : Fin n → Fin (Δ-1) =>
        ∀ m : ℕ, 2 ≤ m → ∀ e : Fin m ↪ Fin n, IsCycle D e →
          (∀ i, e i ∈ S.erase v) → ∃ i j, f (e i) ≠ f (e j)
      (∃ f, good f) ∧ ∀ f, good f → ∃ b : Fin (Δ-1), ∀ c : Fin (Δ-1),
        ∃ m : ℕ, 2 ≤ m ∧ ∃ (e : Fin m ↪ Fin n) (i : Fin m),
          IsCycle D e ∧ e i = v ∧ (∀ j, e j ∈ S) ∧
          (∀ j, j ≠ i → f (e j) = c) ∧
          (c ≠ b → ∀ w, D v w → f w = c → w = e (next i))

variable {n k : ℕ}

/-- Selecting one outgoing neighbour of each colour leaves at most one
neighbour unselected. Any repeated colour must be its colour. -/
lemma one_exception (hk : 0 < k) (A : Finset (Fin n)) (bound : A.card ≤ k+1)
    (f : Fin n → Fin k) (full : ∀ c, ∃ x ∈ A, f x = c) :
    ∃ b : Fin k, ∀ c, c ≠ b → ∀ x ∈ A, f x = c → ∀ y ∈ A, f y = c → x = y := by
  choose g mem right using full
  have inj : Function.Injective g := Function.LeftInverse.injective right
  let B := Finset.univ.image g
  have size : B.card = k := by simp [B, Finset.card_image_of_injective _ inj]
  have sub : B ⊆ A := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    exact mem c
  have small : (A \ B).card ≤ 1 := by rw [Finset.card_sdiff_of_subset sub, size]; omega
  obtain ⟨b, hb⟩ : ∃ b : Fin k, ∀ w ∈ A \ B, f w = b := by
    by_cases h : (A \ B).Nonempty
    · obtain ⟨w, hw⟩ := h
      exact ⟨f w, fun z hz => congrArg f (Finset.card_le_one.mp small z hz w hw)⟩
    · exact ⟨⟨0, hk⟩, fun w hw => (h ⟨w, hw⟩).elim⟩
  refine ⟨b, ?_⟩
  intro c hc x hx ex y hy ey
  have unique (z : Fin n) (hz : z ∈ A) (ez : f z = c) : z = g c := by
    have hzB : z ∈ B := by
      by_contra h
      exact hc (ez.symm.trans (hb z (Finset.mem_sdiff.mpr ⟨hz,h⟩)))
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hzB
    exact congrArg g ((right a).symm.trans ez)
  exact (unique x hx ex).trans (unique y hy ey).symm

lemma rooted (D : Digraph n) (S : Finset (Fin n)) (v : Fin n)
    (bad : ¬ ∃ f : Fin n → Fin k, ∀ m : ℕ, 2 ≤ m → ∀ e : Fin m ↪ Fin n,
      IsCycle D e → (∀ i, e i ∈ S) → ∃ i j, f (e i) ≠ f (e j))
    (f : Fin n → Fin k)
    (good : ∀ m : ℕ, 2 ≤ m → ∀ e : Fin m ↪ Fin n, IsCycle D e →
      (∀ i, e i ∈ S.erase v) → ∃ i j, f (e i) ≠ f (e j)) (c : Fin k) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ (e : Fin m ↪ Fin n) (i : Fin m),
      IsCycle D e ∧ e i = v ∧ (∀ j, e j ∈ S) ∧ (∀ j, j ≠ i → f (e j) = c) := by
  let g := fun x => if x = v then c else f x
  push Not at bad
  obtain ⟨m, hm, e, cyc, mem, mono⟩ := bad g
  have root : ∃ i, e i = v := by
    by_contra! miss
    obtain ⟨i, j, diff⟩ := good m hm e cyc
      (fun j => Finset.mem_erase.mpr ⟨miss j, mem j⟩)
    exact diff (by simpa [g, miss] using mono i j)
  obtain ⟨i, hi⟩ := root
  refine ⟨m, hm, e, i, cyc, hi, mem, ?_⟩
  intro j hji
  have hne : e j ≠ v := hi ▸ e.injective.ne hji
  simpa [g, hne, hi] using mono j i

/-- Distinct colours give disjoint cycles off the common root,
including the case of length two. -/
lemma disjoint_off_root {m p : ℕ} (e : Fin m ↪ Fin n) (d : Fin p ↪ Fin n)
    (i : Fin m) (j : Fin p) (f : Fin n → Fin k) (c b : Fin k) (diff : c ≠ b)
    (he : ∀ t, t ≠ i → f (e t) = c) (hd : ∀ t, t ≠ j → f (d t) = b) :
    ∀ x y, x ≠ i → y ≠ j → e x ≠ d y := by
  intro x y hx hy eq
  exact diff ((he x hx).symm.trans ((congrArg f eq).trans (hd y hy)))

theorem main : H1 → H2 → OMA.R_arxiv_2507_10266_R1.H2 := by
  classical
  intro low high n Δ D loop big size free join conn deg neigh pivot
  by_contra no
  let good := fun (S : Finset (Fin n)) (f : Fin n → Fin (Δ-1)) =>
    ∀ m : ℕ, 2 ≤ m → ∀ e : Fin m ↪ Fin n, IsCycle D e →
      (∀ i, e i ∈ S) → ∃ i j, f (e i) ≠ f (e j)
  let B := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => ¬ ∃ f, good S f)
  have nonempty : B.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rintro ⟨f, hf⟩
    exact no ⟨f, fun m hm e cyc => hf m hm e cyc (fun _ => Finset.mem_univ _)⟩
  obtain ⟨S, hs, minimal⟩ := Finset.exists_min_image B Finset.card nonempty
  have bad : ¬ ∃ f, good S f := (Finset.mem_filter.mp hs).2
  apply high n Δ D loop big size free join conn deg neigh pivot
  refine ⟨S, ?_, ?_⟩
  · by_contra! h
    exact bad (low n Δ D (by omega) free join S (by omega))
  intro v hv
  dsimp only
  constructor
  · change ∃ f, good (S.erase v) f
    by_contra h
    have le := minimal (S.erase v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact (Finset.card_erase_lt_of_mem hv).not_ge le
  intro f hf
  have cycles := rooted D S v bad f hf
  let A := Finset.univ.filter (fun w => D v w)
  have bound : A.card ≤ Δ - 1 + 1 := by
    have h := (deg v).2.1
    rw [OMA.R_arxiv_2507_10266_R1.outDegree_eq_card_filter] at h
    exact h.trans (by omega)
  have full (c : Fin (Δ-1)) : ∃ x ∈ A, f x = c := by
    obtain ⟨m, hm, e, i, cyc, root, _, col⟩ := cycles c
    exact ⟨e (next i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, root ▸ cyc i⟩,
      col _ (OMA.R_arxiv_2507_10266_R1.next_ne_self hm i)⟩
  obtain ⟨b, hb⟩ := one_exception (by omega) A bound f full
  refine ⟨b, ?_⟩
  intro c
  obtain ⟨m, hm, e, i, cyc, root, mem, col⟩ := cycles c
  refine ⟨m, hm, e, i, cyc, root, mem, col, ?_⟩
  intro cb w hw ew
  exact hb c cb w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩) ew _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, root ▸ cyc i⟩)
    (col _ (OMA.R_arxiv_2507_10266_R1.next_ne_self hm i))

/-- A forced outgoing neighbour allows the hole to move to that vertex. -/
lemma move_hole {D : Digraph n} {S : Finset (Fin n)} {v w : Fin n}
    (f : Fin n → Fin k) (c : Fin k) (forced : ∀ x, D v x → f x = c → x = w)
    (good : ∀ m : ℕ, 2 ≤ m → ∀ e : Fin m ↪ Fin n, IsCycle D e →
      (∀ i, e i ∈ S.erase v) → ∃ i j, f (e i) ≠ f (e j)) :
    ∀ m : ℕ, 2 ≤ m → ∀ e : Fin m ↪ Fin n, IsCycle D e →
      (∀ i, e i ∈ S.erase w) → ∃ i j,
        Function.update f v c (e i) ≠ Function.update f v c (e j) := by
  intro m hm e cyc mem
  by_contra! mono
  by_cases hv : ∃ i, e i = v
  · obtain ⟨i, hi⟩ := hv
    have ne : e (next i) ≠ v := hi ▸ e.injective.ne (OMA.R_arxiv_2507_10266_R1.next_ne_self hm i)
    have col : f (e (next i)) = c := by
      simpa [hi, Function.update_of_ne ne] using mono (next i) i
    exact (Finset.mem_erase.mp (mem (next i))).1 (forced _ (hi ▸ cyc i) col)
  · push Not at hv
    obtain ⟨i, j, diff⟩ := good m hm e cyc (fun j =>
      Finset.mem_erase.mpr ⟨hv j, (Finset.mem_erase.mp (mem j)).2⟩)
    exact diff (by simpa [Function.update_of_ne (hv i), Function.update_of_ne (hv j)] using mono i j)

theorem equivalent (low : H1) : H2 ↔ OMA.R_arxiv_2507_10266_R1.H2 := by
  refine ⟨main low, ?_⟩
  intro h n Δ D loop big size free join conn deg neigh pivot
  obtain ⟨f, hf⟩ := h n Δ D loop big size free join conn deg neigh pivot
  rintro ⟨S, hs, all⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨_, cycles⟩ := (all v hv).2 f (fun m hm e cyc _ => hf m hm e cyc)
  obtain ⟨m, hm, e, i, cyc, hi, _, col, _⟩ := cycles (f v)
  have constant (j : Fin m) : f (e j) = f v := by
    by_cases hji : j = i
    · rw [hji, hi]
    exact col j hji
  obtain ⟨x, y, diff⟩ := hf m hm e cyc
  exact diff ((constant x).trans (constant y).symm)

end OMA.R_arxiv_2507_10266_R1_H2_R2
