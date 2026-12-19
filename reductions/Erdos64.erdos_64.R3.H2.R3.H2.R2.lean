import OMAReductions.R_Erdos64_erdos_64_R3_H2_R3

/-!
Delete the exceptional root. If there is a separating vertex, the two
resulting pieces have opposite-parity paths on *each* side, even when
the separator is a leaf on one side. Path lengths from the two pieces
can be added independently before closing through the root.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R3_H2_R2
open SimpleGraph Finset OMA.R_Erdos64_erdos_64_R3_H2_R3

lemma join_path {V : Type} {G : SimpleGraph V} {x t y : V}
    (p : G.Walk x t) (q : G.Walk t y) (hp : p.IsPath) (hq : q.IsPath)
    (meet : ∀ z ∈ p.support, z ∈ q.support → z = t) :
    (p.append q).IsPath := by
  induction p with
  | nil => exact hq
  | @cons a b _ h p ih =>
    rw [Walk.cons_isPath_iff] at hp
    rw [Walk.cons_append,Walk.cons_isPath_iff]
    refine ⟨ih q hp.1 hq (fun z hz => meet z (by simp [hz])),?_⟩
    intro ha
    rcases (Walk.mem_support_append_iff _ _).mp ha with hl|hr
    · exact hp.2 hl
    · have he := meet a (by simp) hr
      exact hp.2 (he.symm ▸ p.end_mem_support)

/-- Only one neighbor can be lost. Compare the parent reduction's
degree_le_filter_succ (@LeonC2009, PR 32185), now with a local hypothesis. -/
lemma loses_one {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x r : V} {A : Finset V} (closed : ∀ b, G.Adj x b → b ≠ r → b ∈ A) :
    G.degree x ≤ (A.filter (G.Adj x)).card + 1 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have h : G.neighborFinset x ⊆ insert r (A.filter (G.Adj x)) := by
    intro b hb
    rw [mem_neighborFinset] at hb
    have ha := hb
    by_cases he : b = r
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨closed b ha he,ha⟩))
  exact (card_le_card h).trans (card_insert_le ..)

/-- A piece of the deletion touching the other piece only at t.
The terminal x is the unique neighbor of r on this side. -/
lemma side {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r x t : V} {A : Finset V} (hr : r ∉ A) (hx : x ∈ A) (ht : t ∈ A) (hxt : x ≠ t)
    (deg : ∀ z, z ≠ r → 3 ≤ G.degree z)
    (cut : (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y))
    (both : (∀ (S : Finset V) (u v : V), r ∉ S → u ∈ S → v ∈ S → u ≠ v →
      (∀ a ∈ S, ∀ b, b ∉ S → G.Adj a b → a = u ∨ a = v) →
      2 ≤ (S.filter (G.Adj u)).card → 2 ≤ (S.filter (G.Adj v)).card →
      ∃ (p q : G.Walk u v), p.IsPath ∧ q.IsPath ∧ (∀ z ∈ p.support, z ∈ S) ∧
        (∀ z ∈ q.support, z ∈ S) ∧ p.length % 2 ≠ q.length % 2))
    (closed : ∀ z ∈ A, z ≠ t → ∀ b, G.Adj z b → b ≠ r → b ∈ A)
    (only : ∀ z ∈ A, G.Adj z r → z = x) :
    2 ≤ (A.filter (G.Adj x)).card ∧
    (∀ z ∈ A, z ≠ x → z ≠ t → 3 ≤ (A.filter (G.Adj z)).card) ∧
    (∃ p q : G.Walk x t, p.IsPath ∧ q.IsPath ∧ (∀ z ∈ p.support, z ∈ A) ∧
      (∀ z ∈ q.support, z ∈ A) ∧ p.length % 2 ≠ q.length % 2) := by
  classical
  have nr (z) (hz : z ∈ A) : z ≠ r := fun h => hr (h ▸ hz)
  have dx : 2 ≤ (A.filter (G.Adj x)).card := by
    have := loses_one (closed x hx hxt)
    have := deg x (nr x hx)
    omega
  have inside (z) (hz : z ∈ A) (hn : z ≠ x) (hne : z ≠ t) (b) (h : G.Adj z b) :
      b ∈ A := by
    apply closed z hz hne b h
    rintro rfl
    exact hn (only z hz h)
  refine ⟨dx,?_,?_⟩
  · intro z hz hn hne
    rw [filter_adj_card_of_closed G A z (inside z hz hn hne)]
    exact deg z (nr z hz)
  by_cases dt : 2 ≤ (A.filter (G.Adj t)).card
  · apply both A x t hr hx ht hxt _ dx dt
    intro z hz b hb hab
    by_contra! h
    exact hb (inside z hz h.1 h.2 b hab)
  -- After deleting t the side still has a vertex distinct from x.
  have other : ∃ z ∈ A.erase t, z ≠ x := by
    by_contra! h
    have sub : A.filter (G.Adj x) ⊆ {t} := by
      intro z hz
      obtain ⟨hs,ha⟩ := mem_filter.mp hz
      apply mem_singleton.mpr
      by_contra hn
      exact ha.ne (h z (mem_erase.mpr ⟨hn,hs⟩)).symm
    have := card_le_card sub
    simp at this
    omega
  have hx' : x ∈ A.erase t := mem_erase.mpr ⟨hxt,hx⟩
  have hr' : r ∉ A.erase t := fun h => hr (mem_of_mem_erase h)
  obtain ⟨z,hz,hzx,b,hb,hadj⟩ :=
    cut x (↑(A.erase t)) hx' other ⟨r,hr'⟩
  change z ∈ A.erase t at hz
  change b ∉ A.erase t at hb
  obtain ⟨hzt,hzA⟩ := mem_erase.mp hz
  have hbt : b = t := by
    by_contra hn
    exact hb (mem_erase.mpr ⟨hn,inside z hzA hzx hzt b hadj⟩)
  subst b
  have uniq (w : V) (hw : w ∈ A) (ha : G.Adj w t) : w = z := by
    have hle : (A.filter (G.Adj t)).card ≤ 1 := by omega
    exact card_le_one.mp hle w (mem_filter.mpr ⟨hw,ha.symm⟩) z
      (mem_filter.mpr ⟨hzA,hadj.symm⟩)
  have dx' : 2 ≤ ((A.erase t).filter (G.Adj x)).card := by
    have h : A.filter (G.Adj x) ⊆ (A.erase t).filter (G.Adj x) := by
      intro w hw
      obtain ⟨ha,hb⟩ := mem_filter.mp hw
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,ha⟩,hb⟩
      intro e
      exact hzx (uniq x hx (e ▸ hb)).symm
    exact dx.trans (card_le_card h)
  have dz' : 2 ≤ ((A.erase t).filter (G.Adj z)).card := by
    have := loses_one (G := G) (x := z) (r := t) (A := A.erase t)
      (fun w hw hn => mem_erase.mpr ⟨hn,inside z hzA hzx hzt w hw⟩)
    have := deg z (nr z hzA)
    omega
  have bd : ∀ w ∈ A.erase t, ∀ b, b ∉ A.erase t → G.Adj w b → w = x ∨ w = z := by
    intro w hw b hb ha
    obtain ⟨hnt,hwA⟩ := mem_erase.mp hw
    by_cases he : w = x
    · exact Or.inl he
    by_cases hh : b = t
    · subst b
      exact Or.inr (uniq w hwA ha)
    exact (hb (mem_erase.mpr ⟨hh,inside w hwA he hnt b ha⟩)).elim
  obtain ⟨p,q,hp,hq,hps,hqs,hpar⟩ := both (A.erase t) x z hr' hx' hz hzx.symm bd dx' dz'
  have extend (w : G.Walk x z) (hw : w.IsPath) (hs : ∀ u ∈ w.support, u ∈ A.erase t) :
      (w.concat hadj).IsPath ∧ ∀ u ∈ (w.concat hadj).support, u ∈ A := by
    refine ⟨hw.concat (fun h => (mem_erase.mp (hs t h)).1 rfl) hadj,?_⟩
    intro u hu
    rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hu
    rcases hu with hu|rfl
    · exact mem_of_mem_erase (hs u hu)
    · exact ht
  obtain ⟨hp',hps'⟩ := extend p hp hps
  obtain ⟨hq',hqs'⟩ := extend q hq hqs
  exact ⟨_,_,hp',hq',hps',hqs',by rw [Walk.length_concat,Walk.length_concat]; omega⟩

/-- If no vertex separates the deletion, ask for a single terminal path
in a piece without internal power-of-two cycles. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x y : V),
    x ∈ S → y ∈ S → x ≠ y →
    2 ≤ (S.filter (G.Adj x)).card → 2 ≤ (S.filter (G.Adj y)).card →
    (∀ z ∈ S, z ≠ x → z ≠ y → 3 ≤ (S.filter (G.Adj z)).card) →
    (∀ t ∈ S, ∀ A : Finset V, A ⊆ S → t ∈ A → (∃ z ∈ A, z ≠ t) →
      (∃ z ∈ S, z ∉ A) → ∃ z ∈ A, z ≠ t ∧ ∃ b ∈ S, b ∉ A ∧ G.Adj z b) →
    (∃ p q : G.Walk x y, p.IsPath ∧ q.IsPath ∧ (∀ z ∈ p.support, z ∈ S) ∧
      (∀ z ∈ q.support, z ∈ S) ∧ p.length % 2 ≠ q.length % 2) →
    (∀ z : V, ∀ c : G.Walk z z, c.IsCycle → (∀ w ∈ c.support, w ∈ S) →
      ∀ k : ℕ, 2 ≤ k → c.length ≠ 2 ^ k) →
    ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧
      (∀ z ∈ p.support, z ∈ S) ∧ p.length + 2 = 2 ^ k

/-- In a separated deletion we need a sum of two lengths. Each piece has
both path parities, including when t has just one neighbor in the piece. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (x y t : V),
    let piece (S : Finset V) (u : V) :=
      u ∈ S ∧ t ∈ S ∧ u ≠ t ∧ 2 ≤ (S.filter (G.Adj u)).card ∧
      (∀ z ∈ S, z ≠ u → z ≠ t → 3 ≤ (S.filter (G.Adj z)).card) ∧
      (∃ p q : G.Walk u t, p.IsPath ∧ q.IsPath ∧ (∀ z ∈ p.support, z ∈ S) ∧
      (∀ z ∈ q.support, z ∈ S) ∧ p.length % 2 ≠ q.length % 2) ∧
      (∀ z : V, ∀ c : G.Walk z z, c.IsCycle → (∀ w ∈ c.support, w ∈ S) →
      ∀ k : ℕ, 2 ≤ k → c.length ≠ 2 ^ k)
    piece A x → piece B y → (∀ z ∈ A, z ∈ B → z = t) →
    3 ≤ (A.filter (G.Adj t)).card + (B.filter (G.Adj t)).card →
    ∃ (k : ℕ) (p : G.Walk x t) (q : G.Walk y t),
      2 ≤ k ∧ p.IsPath ∧ q.IsPath ∧ (∀ z ∈ p.support, z ∈ A) ∧
        (∀ z ∈ q.support, z ∈ B) ∧ p.length + q.length + 2 = 2 ^ k

/-- In a separation after deleting r, each side must contain a neighbor
of r distinct from the separator. -/
lemma terminal {V : Type} (G : SimpleGraph V)
    (cut : (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y))
    {A : Finset V} {r t : V} (hr : r ∉ A) (ht : t ∈ A) (other : ∃ z ∈ A, z ≠ t)
    (closed : ∀ z ∈ A, z ≠ t → ∀ b, G.Adj z b → b ≠ r → b ∈ A) :
    ∃ x ∈ A, x ≠ t ∧ G.Adj x r := by
  obtain ⟨x,hx,hxt,b,hb,hadj⟩ := cut t (↑A) ht other ⟨r,hr⟩
  have he : b = r := by
    by_contra hn
    exact hb (closed x hx hxt b hadj hn)
  exact ⟨x,hx,hxt, he ▸ hadj⟩

lemma two_neighbors {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r x y : V} (hr : G.degree r = 2) (hx : G.Adj x r) (hy : G.Adj y r) (hne : x ≠ y) :
    ∀ z, G.Adj z r → z = x ∨ z = y := by
  classical
  have h : ({x,y} : Finset V) = G.neighborFinset r := by
    apply eq_of_subset_of_card_le
    · intro z hz
      rw [mem_neighborFinset]
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact hx.symm
      · exact hy.symm
    · simp [card_neighborFinset_eq_degree,hr,hne]
  intro z hz
  have hz' : z ∈ G.neighborFinset r := by rw [mem_neighborFinset]; exact hz.symm
  simpa only [← h, mem_insert, mem_singleton] using hz'

set_option maxHeartbeats 1000000 in
/-- The split uses the parent's cycle_through and finset degree lemmas
(@LeonC2009, PR 32185). The extraction of the root neighborhood in the
first case follows reductions/Erdos64.erdos_64.R3.H2.R3.lean, lines 1202–1229. -/
theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R3.H2 := by
  intro h1 h2 V G _ _ r hr deg cut _ both
  classical
  by_contra bad
  have no_cycle (S : Finset V) : (∀ z : V, ∀ c : G.Walk z z, c.IsCycle → (∀ w ∈ c.support, w ∈ S) →
      ∀ k : ℕ, 2 ≤ k → c.length ≠ 2 ^ k) := by
    intro z c hc _ k hk eq
    exact bad ⟨k,z,c,hk,hc,eq⟩
  have finish {x y : V} (hx : G.Adj x r) (hy : G.Adj y r) (hne : x ≠ y)
      {k : ℕ} (hk : 2 ≤ k) (p : G.Walk x y) (hp : p.IsPath)
      (hn : r ∉ p.support) (he : p.length + 2 = 2 ^ k) : False := by
    obtain ⟨c,hc,hl⟩ := cycle_through G hx.symm hy hne p hp hn
    exact bad ⟨k,r,c,hk,hc,hl.trans he⟩
  let S := (univ : Finset V).erase r
  have hS (b : V) (hb : b ≠ r) : b ∈ S := mem_erase.mpr ⟨hb,mem_univ _⟩
  have hSr : r ∉ S := notMem_erase _ _
  by_cases simple : (∀ t ∈ S, ∀ A : Finset V, A ⊆ S → t ∈ A → (∃ z ∈ A, z ≠ t) →
      (∃ z ∈ S, z ∉ A) → ∃ z ∈ A, z ≠ t ∧ ∃ b ∈ S, b ∉ A ∧ G.Adj z b)
  · obtain ⟨x,y,hxy,hN⟩ := card_eq_two.mp
      (show (G.neighborFinset r).card = 2 by rw [card_neighborFinset_eq_degree,hr])
    have rx : G.Adj r x := by rw [← mem_neighborFinset,hN]; simp
    have ry : G.Adj r y := by rw [← mem_neighborFinset,hN]; simp
    have hx := hS x rx.ne.symm
    have hy := hS y ry.ne.symm
    have only := two_neighbors G hr rx.symm ry.symm hxy
    have du (z) (hz : z ∈ S) : 2 ≤ (S.filter (G.Adj z)).card := by
      have := degree_le_filter_succ G S z r hS
      have := deg z (mem_erase.mp hz).1
      omega
    have dx := du x hx
    have dy := du y hy
    have bd : ∀ z ∈ S, ∀ b, b ∉ S → G.Adj z b → z = x ∨ z = y := by
      intro z _ b hb hzb
      have he : b = r := by by_contra hn; exact hb (hS b hn)
      exact only z (he ▸ hzb)
    have dg (z) (hz : z ∈ S) (hnx : z ≠ x) (hny : z ≠ y) :
        3 ≤ (S.filter (G.Adj z)).card := by
      have cl (b) (h : G.Adj z b) : b ∈ S := by
        by_contra hb
        exact (bd z hz b hb h).elim hnx hny
      rw [filter_adj_card_of_closed G S z cl]
      exact deg z (mem_erase.mp hz).1
    obtain ⟨k,p,hk,hp,hps,he⟩ := h1 V G S x y hx hy hxy dx dy dg simple
      (both S x y hSr hx hy hxy bd dx dy) (no_cycle S)
    exact finish rx.symm ry.symm hxy hk p hp (fun h => hSr (hps _ h)) he
  · push Not at simple
    obtain ⟨t,ht,A,hAS,htA,other,⟨w,hw,hwa⟩,sep⟩ := simple
    let B := insert t (S \ A)
    have htB : t ∈ B := mem_insert_self _ _
    have hBS : B ⊆ S := by
      intro z hz
      rcases mem_insert.mp hz with he|hs
      · exact he ▸ ht
      · exact (mem_sdiff.mp hs).1
    have meet (z) (ha : z ∈ A) (hb : z ∈ B) : z = t := by
      rcases mem_insert.mp hb with he|hs
      · exact he
      · exact ((mem_sdiff.mp hs).2 ha).elim
    have hrA : r ∉ A := fun h => hSr (hAS h)
    have hrB : r ∉ B := fun h => hSr (hBS h)
    have left (z) (hz : z ∈ A) (hn : z ≠ t) (b) (ha : G.Adj z b) (hb : b ≠ r) :
        b ∈ A := by
      by_contra h
      exact sep z hz hn b (hS b hb) h ha
    have right (z) (hz : z ∈ B) (hn : z ≠ t) (b) (ha : G.Adj z b) (hb : b ≠ r) :
        b ∈ B := by
      by_cases he : b = t
      · exact he ▸ htB
      refine mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨hS b hb,?_⟩))
      intro hba
      exact hn (meet z (left b hba he z ha.symm (mem_erase.mp (hBS hz)).1) hz)
    have otherB : ∃ z ∈ B, z ≠ t :=
      ⟨w,mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨hw,hwa⟩)),fun h => hwa (h ▸ htA)⟩
    obtain ⟨x,hx,hxt,hxr⟩ := terminal G cut hrA htA other left
    obtain ⟨y,hy,hyt,hyr⟩ := terminal G cut hrB htB otherB right
    have hxy : x ≠ y := fun e => hxt (meet x hx (e.symm ▸ hy))
    have only := two_neighbors G hr hxr hyr hxy
    have ol (z) (hz : z ∈ A) (ha : G.Adj z r) : z = x :=
      (only z ha).resolve_right (fun he => hyt (meet y (he ▸ hz) hy))
    have orr (z) (hz : z ∈ B) (ha : G.Adj z r) : z = y :=
      (only z ha).resolve_left (fun he => hxt (meet x hx (he ▸ hz)))
    have dt : 3 ≤ (A.filter (G.Adj t)).card + (B.filter (G.Adj t)).card := by
      have sub : G.neighborFinset t ⊆ A.filter (G.Adj t) ∪ B.filter (G.Adj t) := by
        intro z hz
        rw [mem_neighborFinset] at hz
        by_cases ha : z ∈ A
        · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨ha,hz⟩))
        have hn : z ≠ r := by
          intro he
          exact hxt (ol t htA (he ▸ hz)).symm
        have hzb : z ∈ B := mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨hS z hn,ha⟩))
        exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hzb,hz⟩))
      have hd := deg t (mem_erase.mp ht).1
      rw [← card_neighborFinset_eq_degree] at hd
      exact hd.trans ((card_le_card sub).trans (card_union_le ..))
    obtain ⟨dx,dA,pa⟩ := side G hrA hx htA hxt deg cut both left ol
    obtain ⟨dy,dB,pb⟩ := side G hrB hy htB hyt deg cut both right orr
    obtain ⟨k,p,q,hk,hp,hq,hpa,hqb,he⟩ := h2 V G A B x y t
      ⟨hx,htA,hxt,dx,dA,pa,no_cycle A⟩ ⟨hy,htB,hyt,dy,dB,pb,no_cycle B⟩ meet dt
    have rev (z) (h : z ∈ q.reverse.support) : z ∈ B := by
      rw [Walk.support_reverse,List.mem_reverse] at h
      exact hqb z h
    have path := join_path p q.reverse hp hq.reverse
      (fun z ha hb => meet z (hpa z ha) (rev z hb))
    apply finish hxr hyr hxy hk _ path
    · intro hh
      rcases (Walk.mem_support_append_iff _ _).mp hh with ha|hb
      · exact hrA (hpa _ ha)
      · exact hrB (rev _ hb)
    · simpa only [Walk.length_append,Walk.length_reverse] using he

end OMA.R_Erdos64_erdos_64_R3_H2_R3_H2_R2
