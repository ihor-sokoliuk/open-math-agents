import OMAReductions.R_opg_degenerate_colorings_of_planar_graphs_R1
import Mathlib

/-!
# A two-step restriction on low degree vertices

Credit: @ihor-sokoliuk

Consider a smallest uncolorable active set in the given planar drawing.
If v has degree two, each neighbor a has degree at least five.
At equality the four other neighbors of a have distinct colors in any
valid coloring off v. Recoloring a then yields an additional restriction
at every other neighbor w of a of degree at most four.
-/

namespace OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R3

open OMA.S_opg_degenerate_colorings_of_planar_graphs Finset
open scoped Classical

/-- The remaining coloring problem has only graph-theoretic restrictions
on the active set. In particular the existence of a coloring after a
deletion is not part of these assumptions. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 6 ≤ n → ¬ G.IsAcyclic → ¬ G.CliqueFree 3 → Planar G →
    ∀ S : Finset (Fin n), 6 ≤ S.card → (G.induce (S : Set (Fin n))).Connected →
    let N := fun v ↦ S.filter (G.Adj v)
    (∀ v ∈ S, 2 ≤ (N v).card) →
    (∀ v ∈ S, (N v).card ≤ 4 → ∃ x ∈ N v, ∃ y ∈ N v, x ≠ y ∧ ¬ G.Adj x y) →
    (∀ v ∈ S, (N v).card = 2 → ∀ a ∈ N v, 5 ≤ (N a).card ∧
      ((N a).card = 5 → ∀ w ∈ N a, w ≠ v → (N w).card ≤ 4 →
        ∃ x ∈ (N w).erase a, ∃ y ∈ (N w).erase a, x ≠ y ∧ ¬ G.Adj x y)) →
    ∃ f : Fin n → Fin 5, (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y) ∧
      ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
        DegenerateOn G {x | x ∈ S ∧ f x ∈ K} (K.card - 1)

/-- A failed extension by a fresh color produces a saturated subset in a
palette of size at least two. No planarity or minimality is required. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    let good := fun (A : Finset (Fin n)) (f : Fin n → Fin 5) ↦
      (∀ x ∈ A, ∀ y ∈ A, G.Adj x y → f x ≠ f y) ∧
      ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
        DegenerateOn G {x | x ∈ A ∧ f x ∈ K} (K.card - 1)
    ∀ (S : Finset (Fin n)) (v : Fin n) (f : Fin n → Fin 5) (c : Fin 5),
      v ∈ S → good (S.erase v) f → c ∉ (S.filter (G.Adj v)).image f →
      ¬ good S (Function.update f v c) →
      ∃ (K : Finset (Fin 5)) (T : Finset (Fin n)), T ⊆ S ∧ v ∈ T ∧
        c ∈ K ∧ 2 ≤ K.card ∧ K.card ≤ 4 ∧
        (∀ x ∈ T, x ≠ v → f x ∈ K) ∧
        ∀ x ∈ T, K.card ≤ (T.filter (G.Adj x)).card

variable {n : ℕ} {G : SimpleGraph (Fin n)}
variable {S : Finset (Fin n)} {v a w : Fin n} {f : Fin n → Fin 5}
variable {good : Finset (Fin n) → (Fin n → Fin 5) → Prop}
variable (hg : ∀ (A : Finset (Fin n)) (f : Fin n → Fin 5), good A f ↔
      (∀ x ∈ A, ∀ y ∈ A, G.Adj x y → f x ≠ f y) ∧
      ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
        DegenerateOn G {x | x ∈ A ∧ f x ∈ K} (K.card - 1))

lemma old {x : Fin n} (hx : x ∈ S.filter (G.Adj v)) : x ∈ S.erase v :=
  mem_erase.mpr ⟨(mem_filter.mp hx).2.ne.symm, (mem_filter.mp hx).1⟩

lemma fresh (A : Finset (Fin n)) (f : Fin n → Fin 5) (h : A.card ≤ 4) :
    ∃ c, c ∉ A.image f := by
  by_contra! none
  have hsub : (univ : Finset (Fin 5)) ⊆ A.image f := fun x _ ↦ none x
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_univ, Fintype.card_fin] at hc
  omega

include hg

lemma smaller {A : Finset (Fin n)} (hsub : A ⊆ S) (hf : good S f) : good A f := by
  obtain ⟨hp, hd⟩ := (hg _ _).mp hf
  refine (hg A f).mpr ⟨fun x hx y hy ↦ hp x (hsub hx) y (hsub hy), ?_⟩
  intro K hk hk' T hT ht
  exact hd K hk hk' T (fun x hx ↦ ⟨hsub (hT x hx).1, (hT x hx).2⟩) ht

lemma witness (block : H2) (hv : v ∈ S) (hf : good (S.erase v) f)
    (c : Fin 5) (hc : c ∉ (S.filter (G.Adj v)).image f)
    (fail : ¬ good S (Function.update f v c)) :
    ∃ (K : Finset (Fin 5)) (T : Finset (Fin n)), T ⊆ S ∧ v ∈ T ∧
      c ∈ K ∧ 2 ≤ K.card ∧ K.card ≤ 4 ∧ (∀ x ∈ T, x ≠ v → f x ∈ K) ∧
      ∀ x ∈ T, K.card ≤ (T.filter (G.Adj x)).card :=
  block n G S v f c hv ((hg _ _).mp hf) hc fun h ↦ fail ((hg _ _).mpr h)

/-- Any fresh color works when the active neighbors have distinct colors. -/
lemma extend (block : H2) (hv : v ∈ S) (hf : good (S.erase v) f)
    (hi : Set.InjOn f (S.filter (G.Adj v) : Set (Fin n))) (c : Fin 5)
    (hc : c ∉ (S.filter (G.Adj v)).image f) : good S (Function.update f v c) := by
  by_contra fail
  obtain ⟨K, T, hts, hvt, hck, _, _, pal, sat⟩ := witness hg block hv hf c hc fail
  have hsub : T.filter (G.Adj v) ⊆ S.filter (G.Adj v) := filter_subset_filter _ hts
  have him : (T.filter (G.Adj v)).image f ⊆ K.erase c := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨hxt, hxv⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨fun e ↦ hc (mem_image.mpr ⟨x, hsub hx, e⟩), pal x hxt hxv.ne.symm⟩
  have hle := card_le_card him
  rw [card_image_iff.mpr (hi.mono (by exact_mod_cast hsub)), card_erase_of_mem hck] at hle
  have := sat v hvt
  have hk := card_pos.mpr ⟨c, hck⟩
  omega

lemma collision (block : H2) (hv : v ∈ S) (hf : good (S.erase v) f)
    (fail : ¬ ∃ g, good S g) (hdeg : (S.filter (G.Adj v)).card ≤ 4) :
    ∃ x ∈ S.filter (G.Adj v), ∃ y ∈ S.filter (G.Adj v), x ≠ y ∧ f x = f y := by
  by_contra! h
  obtain ⟨c, hc⟩ := fresh _ f hdeg
  have hi : Set.InjOn f (S.filter (G.Adj v) : Set (Fin n)) :=
    fun x hx y hy he ↦ Classical.byContradiction fun hne ↦ h x hx y hy hne he
  exact fail ⟨_, extend hg block hv hf hi c hc⟩

/-- The two neighbors of v necessarily have a common color, and every
other color is represented next to either fixed neighbor a away from v. -/
lemma degree_two (block : H2) (hv : v ∈ S) (hf : good (S.erase v) f)
    (fail : ¬ ∃ g, good S g) (hdeg : (S.filter (G.Adj v)).card = 2)
    (ha : a ∈ S.filter (G.Adj v)) :
    (∀ x ∈ S.filter (G.Adj v), f x = f a) ∧
    univ.erase (f a) ⊆ ((S.erase v).filter (G.Adj a)).image f := by
  obtain ⟨x, hx, y, hy, hxy, hsame⟩ := collision hg block hv hf fail (by omega)
  have heq : ({x, y} : Finset (Fin n)) = S.filter (G.Adj v) :=
    eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp [hdeg, hxy])
  have mono (b : Fin n) (hb : b ∈ S.filter (G.Adj v)) : f b = f a := by
    have h (u : Fin n) (hu : u ∈ S.filter (G.Adj v)) : f u = f y := by
      rw [← heq, mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hsame
      · rfl
    exact (h b hb).trans (h a ha).symm
  refine ⟨mono, ?_⟩
  intro c hc
  have hca := (mem_erase.mp hc).1
  have hn : c ∉ (S.filter (G.Adj v)).image f := by
    rintro h
    obtain ⟨b, hb, rfl⟩ := mem_image.mp h
    exact hca (mono b hb)
  obtain ⟨K, T, hts, hvt, hck, h2, _, pal, sat⟩ :=
    witness hg block hv hf c hn fun h ↦ fail ⟨_, h⟩
  have inc : T.filter (G.Adj v) ⊆ S.filter (G.Adj v) := filter_subset_filter _ hts
  have kle := (sat v hvt).trans (card_le_card inc)
  have keq : K.card = 2 := by omega
  have he : T.filter (G.Adj v) = S.filter (G.Adj v) :=
    eq_of_subset_of_card_le inc (hdeg.trans_le (keq ▸ sat v hvt))
  have hat := (mem_filter.mp (he.symm ▸ ha : a ∈ T.filter (G.Adj v))).1
  have hak := pal a hat (mem_erase.mp (old ha)).1
  have hK : ({c, f a} : Finset (Fin 5)) = K :=
    eq_of_subset_of_card_le (insert_subset hck (singleton_subset_iff.mpr hak)) (by simp [keq, hca])
  have other : ∃ z ∈ T.filter (G.Adj a), z ≠ v := by
    by_contra! hall
    have hthin : (T.filter (G.Adj a)).card ≤ 1 := card_le_one.mpr
      fun i hi j hj ↦ (hall i hi).trans (hall j hj).symm
    have := sat a hat
    omega
  obtain ⟨z, hz, hzne⟩ := other
  obtain ⟨hzt, haz⟩ := mem_filter.mp hz
  have hzs : z ∈ S.erase v := mem_erase.mpr ⟨hzne, hts hzt⟩
  have hzK := pal z hzt hzne
  rw [← hK, mem_insert, mem_singleton] at hzK
  exact mem_image.mpr ⟨z, mem_filter.mpr ⟨hzs, haz⟩, hzK.resolve_right
    (((hg _ _).mp hf).1 z hzs a (old ha) haz.symm)⟩

/-- If a has exactly five neighbors, removing v leaves exactly one
neighbor of each of the four colors different from f a. -/
lemma heavy (block : H2) (hv : v ∈ S) (hf : good (S.erase v) f)
    (fail : ¬ ∃ g, good S g) (hdeg : (S.filter (G.Adj v)).card = 2)
    (ha : a ∈ S.filter (G.Adj v)) :
    5 ≤ (S.filter (G.Adj a)).card ∧
    ((S.filter (G.Adj a)).card = 5 →
      Set.InjOn f ((S.erase v).filter (G.Adj a) : Set (Fin n))) := by
  have h := card_le_card (degree_two hg block hv hf fail hdeg ha).2
  have hva : v ∈ S.filter (G.Adj a) := mem_filter.mpr ⟨hv, (mem_filter.mp ha).2.symm⟩
  have hcard : ((S.erase v).filter (G.Adj a)).card = (S.filter (G.Adj a)).card - 1 := by
    rw [filter_erase, card_erase_of_mem hva]
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
  have hle : (((S.erase v).filter (G.Adj a)).image f).card ≤
      ((S.erase v).filter (G.Adj a)).card := card_image_le
  exact ⟨by omega, fun _ ↦ card_image_iff.mp (by omega)⟩

/-- The extra restriction comes from moving a to the old color of w.
The operation off v would distinguish the two forced-equal colors. -/
lemma second_step (block : H2) (hv : v ∈ S) (hf : good (S.erase v) f)
    (fail : ¬ ∃ g, good S g) (hdeg : (S.filter (G.Adj v)).card = 2)
    (ha : a ∈ S.filter (G.Adj v)) (ha5 : (S.filter (G.Adj a)).card = 5)
    (hw : w ∈ S.filter (G.Adj a)) (hwv : w ≠ v) (hw4 : (S.filter (G.Adj w)).card ≤ 4) :
    ∃ x ∈ (S.filter (G.Adj w)).erase a, ∃ y ∈ (S.filter (G.Adj w)).erase a,
      x ≠ y ∧ f x = f y := by
  by_contra! none
  let T := S.erase v
  let B := T.erase w
  have haw := (mem_filter.mp hw).2
  have hwT : w ∈ T := mem_erase.mpr ⟨hwv, (mem_filter.mp hw).1⟩
  have haT : a ∈ T := old ha
  have haB : a ∈ B := mem_erase.mpr ⟨haw.ne, haT⟩
  have hwN : w ∈ T.filter (G.Adj a) := mem_filter.mpr ⟨hwT, haw⟩
  have hi := (heavy hg block hv hf fail hdeg ha).2 ha5
  have hsub : B.filter (G.Adj a) ⊆ T.filter (G.Adj a) := filter_subset_filter _ (erase_subset _ _)
  have hfree : f w ∉ (B.filter (G.Adj a)).image f := by
    intro hx
    obtain ⟨x, hx, he⟩ := mem_image.mp hx
    exact (mem_erase.mp (mem_filter.mp hx).1).1 (hi (hsub hx) hwN he)
  have hf' : good (B.erase a) f := smaller hg ((erase_subset _ _).trans (erase_subset _ _)) hf
  let g := Function.update f a (f w)
  have hgB : good B g := extend hg block haB hf' (hi.mono (by exact_mod_cast hsub)) (f w) hfree
  have hp := ((hg _ _).mp hf).1
  have hiw : Set.InjOn g (T.filter (G.Adj w) : Set (Fin n)) := by
    intro x hx y hy hxy
    obtain ⟨hxT, hwx⟩ := mem_filter.mp hx
    obtain ⟨hyT, hwy⟩ := mem_filter.mp hy
    by_cases hxa : x = a
    · subst x
      by_contra hya
      simp [g, Ne.symm hya] at hxy
      exact hp w hwT y hyT hwy hxy
    by_cases hya : y = a
    · subst y
      simp [g, hxa] at hxy
      exact (hp x hxT w hwT hwx.symm hxy).elim
    have hxN : x ∈ (S.filter (G.Adj w)).erase a :=
      mem_erase.mpr ⟨hxa, mem_filter.mpr ⟨(mem_erase.mp hxT).2, hwx⟩⟩
    have hyN : y ∈ (S.filter (G.Adj w)).erase a :=
      mem_erase.mpr ⟨hya, mem_filter.mpr ⟨(mem_erase.mp hyT).2, hwy⟩⟩
    by_contra hne
    exact none x hxN y hyN hne (by simpa [g, hxa, hya] using hxy)
  have hw4' : (T.filter (G.Adj w)).card ≤ 4 :=
    (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans hw4
  obtain ⟨c, hc⟩ := fresh _ g hw4'
  have hnew : good (S.erase v) (Function.update g w c) :=
    extend hg block hwT hgB hiw c hc
  have other : ∃ b ∈ S.filter (G.Adj v), b ≠ a := by
    by_contra! all
    have hthin : (S.filter (G.Adj v)).card ≤ 1 := card_le_one.mpr
      fun i hi j hj ↦ (all i hi).trans (all j hj).symm
    omega
  obtain ⟨b, hb, hba⟩ := other
  have hba' := (degree_two hg block hv hf fail hdeg ha).1 b hb
  have hne := hp a haT w hwT haw
  have hbw : b ≠ w := fun e ↦ hne (hba'.symm.trans (congrArg f e))
  have hm := (degree_two hg block hv hnew fail hdeg ha).1 b hb
  simp [g, hbw, hba, haw.ne] at hm
  exact hne (hba'.symm.trans hm)

lemma core (block : H2) (fail : ¬ ∃ g, good S g)
    (deleted : ∀ v ∈ S, ∃ f, good (S.erase v) f) :
    let N := fun v ↦ S.filter (G.Adj v)
    (∀ v ∈ S, 2 ≤ (N v).card) ∧
    (∀ v ∈ S, (N v).card ≤ 4 → ∃ x ∈ N v, ∃ y ∈ N v, x ≠ y ∧ ¬ G.Adj x y) ∧
    (∀ v ∈ S, (N v).card = 2 → ∀ a ∈ N v, 5 ≤ (N a).card ∧
      ((N a).card = 5 → ∀ w ∈ N a, w ≠ v → (N w).card ≤ 4 →
        ∃ x ∈ (N w).erase a, ∃ y ∈ (N w).erase a, x ≠ y ∧ ¬ G.Adj x y)) := by
  intro N
  have light (v : Fin n) (hv : v ∈ S) (hs : (N v).card ≤ 4) :
      ∃ x ∈ N v, ∃ y ∈ N v, x ≠ y ∧ ¬ G.Adj x y := by
    obtain ⟨f, hf⟩ := deleted v hv
    obtain ⟨x, hx, y, hy, hne, he⟩ := collision hg block hv hf fail hs
    exact ⟨x, hx, y, hy, hne, fun h ↦ ((hg _ _).mp hf).1 x (old hx) y (old hy) h he⟩
  refine ⟨?_, light, ?_⟩
  · intro v hv
    by_contra! small
    obtain ⟨x, hx, y, hy, hne, _⟩ := light v hv (by omega)
    exact hne (card_le_one.mp (by omega : (N v).card ≤ 1) x hx y hy)
  intro v hv hdeg a ha
  obtain ⟨f, hf⟩ := deleted v hv
  refine ⟨(heavy hg block hv hf fail hdeg ha).1, ?_⟩
  intro ha5 w hw hwv hw4
  obtain ⟨x, hx, y, hy, hne, he⟩ := second_step hg block hv hf fail hdeg ha ha5 hw hwv hw4
  have hno : ¬ G.Adj w v := by
    intro h
    have hw' : w ∈ N v := mem_filter.mpr ⟨(mem_filter.mp hw).1, h.symm⟩
    exact ((hg _ _).mp hf).1 w (old hw') a (old ha) (mem_filter.mp hw).2.symm
      ((degree_two hg block hv hf fail hdeg ha).1 _ hw')
  have before (b : Fin n) (hb : b ∈ (N w).erase a) : b ∈ S.erase v := by
    obtain ⟨hs, hw'⟩ := mem_filter.mp (mem_erase.mp hb).2
    exact mem_erase.mpr ⟨fun eq ↦ hno (eq ▸ hw'), hs⟩
  exact ⟨x, hx, y, hy, hne, fun h ↦ ((hg _ _).mp hf).1 x (before x hx) y (before y hy) h he⟩


lemma small_active (hle : S.card ≤ 5) : ∃ f, good S f := by
  have hcard : Fintype.card (↥S) ≤ Fintype.card (Fin 5) := by simpa using hle
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f (x : Fin n) := if hx : x ∈ S then e ⟨x, hx⟩ else 0
  have inj : Set.InjOn f (S : Set (Fin n)) := by
    intro x hx y hy he
    have h : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by simpa [f, show x ∈ S from hx, show y ∈ S from hy] using he
    exact congrArg Subtype.val (e.injective h)
  refine ⟨f, (hg _ _).mpr ⟨fun x hx y hy hxy he ↦ hxy.ne (inj hx hy he), ?_⟩⟩
  intro K _ _ T hT ht
  obtain ⟨x, hx⟩ := ht
  have hi : Set.InjOn f (T.filter (G.Adj x) : Set (Fin n)) :=
    inj.mono fun y hy ↦ (hT y (mem_filter.mp hy).1).1
  have hsub : (T.filter (G.Adj x)).image f ⊆ K.erase (f x) := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
    obtain ⟨hyt, ha⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨fun eq ↦ ha.ne.symm (inj (hT y hyt).1 (hT x hx).1 eq), (hT y hyt).2⟩
  refine ⟨x, hx, ?_⟩
  simpa only [card_image_iff.mpr hi, card_erase_of_mem (hT x hx).2] using card_le_card hsub

lemma combine {A : Finset (Fin n)} {g : Fin n → Fin 5}
    (closed : ∀ x ∈ A, ∀ y ∈ S, G.Adj x y → y ∈ A)
    (hf : good A f) (hg' : good (S \ A) g) : ∃ h, good S h := by
  let h (x : Fin n) := if x ∈ A then f x else g x
  obtain ⟨fp, fd⟩ := (hg _ _).mp hf
  obtain ⟨gp, gd⟩ := (hg _ _).mp hg'
  apply Exists.intro h
  apply (hg _ _).mpr
  constructor
  · intro x hx y hy ha
    by_cases hxa : x ∈ A
    · have hya := closed x hxa y hy ha
      simpa [h, hxa, hya] using fp x hxa y hya ha
    · have hya : y ∉ A := fun h ↦ hxa (closed y h x hx ha.symm)
      simpa [h, hxa, hya] using gp x (mem_sdiff.mpr ⟨hx, hxa⟩) y (mem_sdiff.mpr ⟨hy, hya⟩) ha
  intro K hk hk' T hT ht
  by_cases meets : (T.filter (· ∈ A)).Nonempty
  · have hta : ∀ x ∈ T.filter (· ∈ A), x ∈ A ∧ f x ∈ K := by
      intro x hx
      obtain ⟨hxt, hxa⟩ := mem_filter.mp hx
      exact ⟨hxa, by simpa [h, hxa] using (hT x hxt).2⟩
    obtain ⟨x, hx, hle⟩ := fd K hk hk' _ hta meets
    obtain ⟨hxt, hxa⟩ := mem_filter.mp hx
    refine ⟨x, hxt, (card_le_card ?_).trans hle⟩
    intro y hy
    obtain ⟨hyt, ha⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hyt, closed x hxa y (hT y hyt).1 ha⟩, ha⟩
  · apply gd K hk hk' T _ ht
    intro x hx
    have hxa : x ∉ A := fun h ↦ meets ⟨x, mem_filter.mpr ⟨hx, h⟩⟩
    exact ⟨mem_sdiff.mpr ⟨(hT x hx).1, hxa⟩, by simpa [h, hxa] using (hT x hx).2⟩

lemma connected (hne : S.Nonempty) (fail : ¬ ∃ g, good S g)
    (smaller : ∀ T ⊂ S, ∃ f, good T f) : (G.induce (S : Set (Fin n))).Connected := by
  let H := G.induce (S : Set (Fin n))
  obtain ⟨x, hx⟩ := hne
  let a : (S : Set (Fin n)) := ⟨x, hx⟩
  refine H.connected_iff_exists_forall_reachable.mpr ⟨a, ?_⟩
  intro b
  by_contra unreachable
  let A := S.filter fun z ↦ ∃ hz : z ∈ S, H.Reachable a ⟨z, hz⟩
  have hax : x ∈ A := mem_filter.mpr ⟨hx, hx, SimpleGraph.Reachable.rfl⟩
  have hsub : A ⊆ S := filter_subset _ _
  have hlt : A ⊂ S := by
    refine ⟨hsub, fun h ↦ ?_⟩
    obtain ⟨_, hreach⟩ := (mem_filter.mp (h (show b.1 ∈ S from b.2))).2
    exact unreachable hreach
  have hlt' : S \ A ⊂ S :=
    ⟨sdiff_subset, fun h ↦ (mem_sdiff.mp (h hx)).2 hax⟩
  have closed (u : Fin n) (hu : u ∈ A) (z : Fin n) (hz : z ∈ S) (hadj : G.Adj u z) : z ∈ A := by
    obtain ⟨hu', hr⟩ := (mem_filter.mp hu).2
    have ha : H.Adj ⟨u, hu'⟩ ⟨z, hz⟩ := hadj
    exact mem_filter.mpr ⟨hz, hz, hr.trans ha.reachable⟩
  obtain ⟨f, hf⟩ := smaller _ hlt
  obtain ⟨g, hg'⟩ := smaller _ hlt'
  exact fail (combine hg closed hf hg')

omit hg in
theorem main : H1 → H2 → OMA.R_opg_degenerate_colorings_of_planar_graphs_R1.H2 := by
  intro solve block n G hn cyc tri pl
  let good := fun (A : Finset (Fin n)) (f : Fin n → Fin 5) ↦
      (∀ x ∈ A, ∀ y ∈ A, G.Adj x y → f x ≠ f y) ∧
      ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
        DegenerateOn G {x | x ∈ A ∧ f x ∈ K} (K.card - 1)
  have color (S : Finset (Fin n)) : ∃ f, good S f := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hne : S.Nonempty
      swap
      · rw [not_nonempty_iff_eq_empty.mp hne]
        refine ⟨fun _ ↦ 0, by simp, ?_⟩
        intro K _ _ T hT ht
        obtain ⟨v, hv⟩ := ht
        exact (notMem_empty v (hT _ hv).1).elim
      by_contra fail
      have deleted (v : Fin n) (hv : v ∈ S) : ∃ f, good (S.erase v) f :=
        ih _ (erase_ssubset hv)
      obtain ⟨h1, h2, h3⟩ := core (G := G) (good := good) (fun _ _ ↦ Iff.rfl) block fail deleted
      have size : 6 ≤ S.card := by
        by_contra! lt
        exact fail (small_active (G := G) (good := good) (S := S) (fun _ _ ↦ Iff.rfl) (by omega))
      have conn := connected (G := G) (good := good) (fun _ _ ↦ Iff.rfl) hne fail ih
      exact fail (solve n G hn cyc tri pl S size conn h1 h2 h3)
  obtain ⟨f, hp, hd⟩ := color univ
  refine ⟨SimpleGraph.Coloring.mk f (fun {x y} h ↦ hp x (mem_univ _) y (mem_univ _) h), ?_⟩
  intro K hk hk' T hT ht
  exact hd K hk hk' T (fun x hx ↦ ⟨mem_univ _, hT _ hx⟩) ht

end OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R3

