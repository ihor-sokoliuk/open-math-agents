import OMAReductions.R_arxiv_2507_10266_R1_H2_R2

-- Step arxiv-2507.10266.R1.H2.R2.H1
-- Credit: @ihor-sokoliuk
-- The single missing arc argument extends the small-order proof from
-- https://github.com/lefttosolve2/open-math-agents/pull/162760

/-! A set of size Δ+1 has two disjoint pairs each missing an arc.
Otherwise the missing pairs lie in a star or in a triangle. These give
the forbidden biclique and forbidden join respectively. -/

open OMA.S_arxiv_2507_10266

namespace OMA.SmallDigraphSets

variable {n Δ : ℕ} (D : Digraph n)

/-- Any monochromatic arc must run from a representative to a
nonrepresentative, so two consecutive arcs cannot be monochromatic. -/
lemma colour_by (S T : Finset (Fin n)) (r : Fin n → Fin n) (hk : 2 ≤ Δ)
    (size : T.card ≤ Δ-1) (mem : ∀ x ∈ S, r x ∈ T)
    (orient : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D x y → r x = r y → x ∈ T ∧ y ∉ T) :
    ∃ f : Fin n → Fin (Δ-1), ∀ m : ℕ, 2 ≤ m → ∀ e : Fin m ↪ Fin n,
      IsCycle D e → (∀ i, e i ∈ S) → ∃ i j, f (e i) ≠ f (e j) := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card T ≤ Fintype.card (Fin (Δ-1)) by simpa using size)
  let f : Fin n → Fin (Δ-1) := fun x =>
    if h : x ∈ S then g ⟨r x, mem x h⟩ else ⟨0, by omega⟩
  refine ⟨f, ?_⟩
  intro m hm e cyc hs
  by_contra! mono
  have step (i : Fin m) : e i ∈ T ∧ e (next i) ∉ T := by
    have eq := mono i (next i)
    simp only [f, hs, ↓reduceDIte] at eq
    exact orient _ (hs i) _ (hs (next i))
      (e.injective.ne (OMA.R_arxiv_2507_10266_R1.next_ne_self hm i).symm) (cyc i)
      (congrArg Subtype.val (g.injective eq))
  let i : Fin m := ⟨0, by omega⟩
  exact (step i).2 (step (next i)).1

lemma missing (free : ∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e)
    (T : Finset (Fin n)) (size : Δ ≤ T.card) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ D x y := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin Δ) ≤ Fintype.card T by simpa using size)
  let e := g.trans (Function.Embedding.subtype (fun x => x ∈ T))
  by_contra! h
  apply free e
  intro i j ne
  exact h _ (g i).property _ (g j).property (e.injective.ne ne)

/-- A pairwise intersecting family of missing pairs that is not a star
is supported on three vertices. -/
lemma triangle (S : Finset (Fin n)) (a b : Fin n) (ha : a ∈ S) (hb : b ∈ S)
    (ab : a ≠ b) (nab : ¬ D a b)
    (miss : ∀ z ∈ S, ∃ x ∈ S.erase z, ∃ y ∈ S.erase z, x ≠ y ∧ ¬ D x y)
    (hit : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ D x y → ∀ z ∈ S, ∀ w ∈ S, z ≠ w → ¬ D z w →
      x = z ∨ x = w ∨ y = z ∨ y = w) :
    ∃ c ∈ S, c ≠ a ∧ c ≠ b ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ D x y →
      (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) := by
  obtain ⟨p, hp, q, hq, pq, npq⟩ := miss a ha
  obtain ⟨r, hr, s, hs, rs, nrs⟩ := miss b hb
  simp only [Finset.mem_erase] at hp hq hr hs
  have cross := hit a ha b hb ab nab
  have cross' := hit p hp.2 q hq.2 pq npq
  have cross'' := hit r hr.2 s hs.2 rs nrs
  have hpq := cross p hp.2 q hq.2 pq npq
  have hrs := cross r hr.2 s hs.2 rs nrs
  have mixed := cross' r hr.2 s hs.2 rs nrs
  let c := if p = b then q else p
  have hc : c ∈ S ∧ c ≠ a ∧ c ≠ b := by unfold c; split <;> grind
  refine ⟨c, hc.1, hc.2.1, hc.2.2, ?_⟩
  intro x hx y hy xy nxy
  have h1 := cross x hx y hy xy nxy
  have h2 := cross' x hx y hy xy nxy
  have h3 := cross'' x hx y hy xy nxy
  unfold c
  split <;> grind only

lemma disjoint_missing (S : Finset (Fin n)) (size : S.card = Δ+1)
    (free : ∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e)
    (join : ∀ (e : Fin (Δ - 2) ↪ Fin n) (t : Fin 3 ↪ Fin n),
      IsBiclique D e → ¬ ∀ i j, e i ≠ t j ∧ D (e i) (t j) ∧ D (t j) (e i)) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ D a b ∧
      ∃ c ∈ S, ∃ d ∈ S, c ≠ d ∧ ¬ D c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  by_contra h
  have hit : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ D x y → ∀ z ∈ S, ∀ w ∈ S, z ≠ w → ¬ D z w →
      x = z ∨ x = w ∨ y = z ∨ y = w := by
    intro x hx y hy xy nxy z hz w hw zw nzw
    by_contra! bad
    exact h ⟨x,hx,y,hy,xy,nxy,z,hz,w,hw,zw,nzw,bad⟩
  obtain ⟨a, ha, b, hb, ab, nab⟩ := missing D free S (by omega)
  have miss := fun z (hz : z ∈ S) => missing D free (S.erase z)
    (by rw [Finset.card_erase_of_mem hz]; omega)
  obtain ⟨c, hc, ca, cb, tri⟩ := triangle D S a b ha hb ab nab miss hit
  let T := S \ {a,b,c}
  have small : ({a,b,c} : Finset (Fin n)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have sz : T.card = Δ-2 := by
    have three : ({a,b,c} : Finset (Fin n)).card = 3 := by
      simp [ab, ca.symm, cb.symm]
    unfold T
    rw [Finset.card_sdiff_of_subset small, three, size]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (Δ-2)) ≤ Fintype.card T by simp [sz])
  let e := g.trans (Function.Embedding.subtype (fun x => x ∈ T))
  let t : Fin 3 ↪ Fin n := ⟨![a,b,c], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ab, ab.symm, ca, ca.symm, cb, cb.symm]⟩
  have inside (i) : e i ∈ S ∧ e i ≠ a ∧ e i ≠ b ∧ e i ≠ c := by
    have he : e i ∈ T := (g i).property
    simpa [T] using he
  have all (i) (x) (hx : x ∈ S) (ne : e i ≠ x) : D (e i) x ∧ D x (e i) := by
    have hi := inside i
    constructor
    · by_contra bad
      have := (tri _ hi.1 _ hx ne bad).1
      grind
    · by_contra bad
      have := (tri _ hx _ hi.1 ne.symm bad).2
      grind
  apply join e t (fun i j ne => (all i _ (inside j).1 (e.injective.ne ne)).1)
  intro i j
  have hj : t j = a ∨ t j = b ∨ t j = c := by
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hin : t j ∈ S := by grind
  have hi := inside i
  have hne : e i ≠ t j := by grind
  exact ⟨hne, all i _ hin hne⟩

end OMA.SmallDigraphSets

open OMA.SmallDigraphSets

theorem OMA.solution : OMA.R_arxiv_2507_10266_R1_H2_R2.H1 := by
  intro n Δ D hk free join S size
  by_cases small : S.card ≤ Δ-1
  · apply colour_by D S S id hk small (fun _ h => h)
    intro x _ y _ ne _ eq
    exact (ne eq).elim
  by_cases h : S.card = Δ
  · obtain ⟨a, ha, b, hb, ab, nab⟩ := missing D free S h.ge
    apply colour_by D S (S.erase a) (fun x => if x = a then b else x) hk
      (by rw [Finset.card_erase_of_mem ha, h])
    · intro x hx
      simp only [Finset.mem_erase]
      split <;> grind
    · intro x hx y hy ne d eq
      simp only [Finset.mem_erase]
      grind
  obtain ⟨a, ha, b, hb, ab, nab, c, hc, d, hd, cd, ncd, ac, ad, bc, bd⟩ :=
    disjoint_missing D S (show S.card = Δ+1 by omega) free join
  have hc' : c ∈ S.erase a := Finset.mem_erase.mpr ⟨ac.symm, hc⟩
  apply colour_by D S ((S.erase a).erase c)
    (fun x => if x = a then b else if x = c then d else x) hk
    (by rw [Finset.card_erase_of_mem hc', Finset.card_erase_of_mem ha]; omega)
  · intro x hx
    simp only [Finset.mem_erase]
    grind
  · intro x hx y hy ne edge eq
    simp only [Finset.mem_erase]
    grind
