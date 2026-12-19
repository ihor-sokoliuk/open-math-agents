import OMAReductions.R_Erdos64_erdos_64_R3_H2_R3_H1_R1
import Mathlib.Tactic

/-!
# First and last edges of four-step paths

Credit: @ihor-sokoliuk

Consider paths x-a-b-c-y for which the middle vertex b is adjacent to
neither endpoint. In the absence of 4- and 8-cycles, for fixed endpoints
all such paths share their first edge or all share their last edge.
The two open cases separate uniqueness, with local order bounds, from
a genuine branch producing a six-cycle. The cut condition and the
degree-three endpoint condition remain available in both cases.
-/

open SimpleGraph Finset
open scoped Classical
namespace OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R2
variable {V : Type} {G : SimpleGraph V}

theorem square {x y a b : V} (h : x ≠ y) (ha : G.Adj x a) (hb : G.Adj y a)
    (hc : G.Adj x b) (hd : G.Adj y b) (hne : a ≠ b) :
    ∃ w : G.Walk x x, w.IsCycle ∧ w.length = 4 := by
  let w := Walk.cons ha (.cons hb.symm (.cons hd (.cons hc.symm .nil)))
  refine ⟨w,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,?_⟩,rfl⟩
  · apply Walk.IsPath.mk'
    change [a,y,b,x].Nodup
    have := ha.ne
    have := hb.ne
    have := hc.ne
    have := hd.ne
    simp
    grind
  change 3 ≤ 4
  decide

/-- In a graph with no squares, two simple four-step paths with the
same endpoints and different edges at both ends make an octagon,
provided neither middle vertex is adjacent to an endpoint. -/
theorem octagon_of_crossing
    (unique : ∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    {x y a b c d e f : V} (hxy : x ≠ y)
    (hxa : G.Adj x a) (hab : G.Adj a b) (hbc : G.Adj b c) (hcy : G.Adj c y)
    (hxb : x ≠ b) (hyb : y ≠ b) (hac : a ≠ c) (nxb : ¬ G.Adj x b) (nyb : ¬ G.Adj y b)
    (hxd : G.Adj x d) (hde : G.Adj d e) (hef : G.Adj e f) (hfy : G.Adj f y)
    (hxe : x ≠ e) (hye : y ≠ e) (hdf : d ≠ f) (nxe : ¬ G.Adj x e) (nye : ¬ G.Adj y e)
    (had : a ≠ d) (hcf : c ≠ f) :
    ∃ w : G.Walk x x, w.IsCycle ∧ w.length = 8 := by
  have hxc : ¬ G.Adj x c := fun g => hac (unique x b a c hxb hxa hab.symm g hbc)
  have hxf : ¬ G.Adj x f := fun g => hdf (unique x e d f hxe hxd hde.symm g hef)
  have hbe : b ≠ e := by
    rintro rfl
    exact had (unique x b a d hxb hxa hab.symm hxd hde.symm)
  have h₁ := hxa.ne
  have h₂ := hab.ne
  have h₃ := hbc.ne
  have h₄ := hcy.ne
  have h₅ := hxd.ne
  have h₆ := hde.ne
  have h₇ := hef.ne
  have h₈ := hfy.ne
  have h₉ := hbc.symm
  have h₁₀ := hef.symm
  have h₁₁ := hcy.symm
  have h₁₂ := hfy.symm
  let w := Walk.cons hxa (.cons hab (.cons hbc (.cons hcy (.cons hfy.symm
    (.cons hef.symm (.cons hde.symm (.cons hxd.symm .nil)))))))
  refine ⟨w,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,?_⟩,rfl⟩
  · apply Walk.IsPath.mk'
    change [a,b,c,y,f,e,d,x].Nodup
    simp
    grind
  change 3 ≤ 8
  decide

/-- Two paths sharing their first edge and diverging at their final
edges give a six-cycle starting at the shared neighbour. -/
theorem hexagon_of_branch
    (unique : ∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    {a b c y e f : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcy : G.Adj c y)
    (hae : G.Adj a e) (hef : G.Adj e f) (hfy : G.Adj f y)
    (hyb : y ≠ b) (hye : y ≠ e) (hac : a ≠ c) (haf : a ≠ f)
    (nyb : ¬ G.Adj y b) (nye : ¬ G.Adj y e) (hcf : c ≠ f) :
    ∃ w : G.Walk a a, w.IsCycle ∧ w.length = 6 := by
  have hbe : b ≠ e := by
    rintro rfl
    exact hcf (unique y b c f hyb hcy.symm hbc hfy.symm hef)
  have h₁ := hab.ne
  have h₂ := hbc.ne
  have h₃ := hcy.ne
  have h₄ := hfy.ne
  have h₅ := hef.ne
  have h₆ := hae.ne
  have h₇ := hcy.symm
  have h₈ := hfy.symm
  let w := Walk.cons hab (.cons hbc (.cons hcy (.cons hfy.symm (.cons hef.symm (.cons hae.symm .nil)))))
  refine ⟨w,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,?_⟩,rfl⟩
  · apply Walk.IsPath.mk'
    change [b,c,y,f,e,a].Nodup
    simp
    grind
  change 3 ≤ 6
  decide

/-- Classify four-step paths having no edge between their middle
vertex and either endpoint. If ambiguity occurs, orient the paths so
that the first edge is forced and the final edges are different. -/
theorem path_alternative
    (unique : ∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (no8 : ∀ v : V, ∀ w : G.Walk v v, w.IsCycle → w.length ≠ 8) :
  let P := fun x y a b c => x ≠ y ∧ G.Adj x a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c y ∧
    x ≠ b ∧ y ≠ b ∧ a ≠ c ∧ ¬ G.Adj x b ∧ ¬ G.Adj y b
  (∀ x y, (∀ a b c d e f, P x y a b c → P x y d e f → a = d) ∨
          (∀ a b c d e f, P x y a b c → P x y d e f → c = f)) ∧
  ((∀ x y a b c d e f, P x y a b c → P x y d e f → a = d ∧ b = e ∧ c = f) ∨
    ∃ x y a b c e f, P x y a b c ∧ P x y a e f ∧ c ≠ f ∧
      (∀ d g l, P x y d g l → d = a) ∧ ∃ w : G.Walk a a, w.IsCycle ∧ w.length = 6) := by
  intro P
  have share {x y a b c d e f} (h : P x y a b c) (k : P x y d e f) :
      a = d ∨ c = f := by
    by_contra! hdiff
    obtain ⟨hx,ha,hb,hc,hy,hxb,hyb,hac,nx,ny⟩ := h
    obtain ⟨_,hd,he,hf,hz,hxe,hye,hdf,mx,my⟩ := k
    obtain ⟨w,hw,hl⟩ := octagon_of_crossing unique hx ha hb hc hy hxb hyb hac nx ny
      hd he hf hz hxe hye hdf mx my hdiff.1 hdiff.2
    exact no8 _ w hw hl
  have star (x y) : (∀ a b c d e f, P x y a b c → P x y d e f → a = d) ∨
      (∀ a b c d e f, P x y a b c → P x y d e f → c = f) := by
    by_cases hend : ∀ a b c d e f, P x y a b c → P x y d e f → c = f
    · exact Or.inr hend
    push Not at hend
    obtain ⟨a,b,c,d,e,f,h,k,hcf⟩ := hend
    have had := (share h k).resolve_right hcf
    subst d
    have forced {u v w} (l : P x y u v w) : u = a := by
      by_contra hun
      exact hcf (((share l h).resolve_left hun).symm.trans ((share l k).resolve_left hun))
    exact Or.inl fun _ _ _ _ _ _ l r => (forced l).trans (forced r).symm
  refine ⟨star,?_⟩
  by_cases hend : ∀ x y a b c d e f, P x y a b c → P x y d e f → c = f
  · left
    have rev {x y a b c} (h : P x y a b c) : P y x c b a := by
      obtain ⟨hxy,ha,hb,hc,hy,hxb,hyb,hac,nx,ny⟩ := h
      exact ⟨hxy.symm,hy.symm,hc.symm,hb.symm,ha.symm,hyb,hxb,hac.symm,ny,nx⟩
    intro x y a b c d e f h k
    have had := hend _ _ _ _ _ _ _ _ (rev h) (rev k)
    have hcf := hend _ _ _ _ _ _ _ _ h k
    subst d f
    obtain ⟨_,_,hab,hbc,_,_,_,hac,_⟩ := h
    obtain ⟨_,_,hae,hec,_⟩ := k
    exact ⟨rfl,unique a c b e hac hab hbc.symm hae hec.symm,rfl⟩
  right
  push Not at hend
  obtain ⟨x,y,a,b,c,d,e,f,h,k,hcf⟩ := hend
  have hfst := (star x y).resolve_right (fun l => hcf (l _ _ _ _ _ _ h k))
  have had := hfst _ _ _ _ _ _ h k
  subst d
  refine ⟨x,y,a,b,c,e,f,h,k,hcf,fun _ _ _ l => hfst _ _ _ _ _ _ l h,?_⟩
  obtain ⟨_,_,ha,hb,hc,_,hyb,hac,_,nyb⟩ := h
  obtain ⟨_,_,hd,he,hf,_,hye,haf,_,nye⟩ := k
  exact hexagon_of_branch unique ha hb hc hd he hf hyb hye hac haf nyb nye hcf

/-- At most one of the other neighbours of c is adjacent to b, so the
edge b-c extends to a two-edge path with nonadjacent endpoints. -/
theorem extend_edge [Fintype V] [DecidableRel G.Adj] (hmin : 3 ≤ G.minDegree)
    (unique : ∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (b c : V) (h : G.Adj b c) : ∃ y : V, G.Adj c y ∧ y ≠ b ∧ ¬ G.Adj y b := by
  have hbc := (G.mem_neighborFinset c b).mpr h.symm
  have hcard : 1 < ((G.neighborFinset c).erase b).card := by
    rw [card_erase_of_mem hbc,card_neighborFinset_eq_degree]
    have := hmin.trans (G.minDegree_le_degree c)
    omega
  obtain ⟨y,hy,z,hz,hyz⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨hyb,hy'⟩ := mem_erase.mp hy
  obtain ⟨hzb,hz'⟩ := mem_erase.mp hz
  have hcy := (G.mem_neighborFinset c y).mp hy'
  have hcz := (G.mem_neighborFinset c z).mp hz'
  by_cases hyy : G.Adj y b
  · exact ⟨z,hcz,hzb,fun hzz => hyz (unique b c y z h.ne hyy.symm hcy hzz.symm hcz)⟩
  exact ⟨y,hcy,hyb,hyy⟩

/-- Each admissible prefix of length three extends to at least one
four-step path of the required form. Compare the two local counts. -/
theorem prefix_bound [Fintype V] [DecidableRel G.Adj] (hmin : 3 ≤ G.minDegree)
    (unique : ∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) :
  let T := fun x a => (G.neighborFinset a).filter (fun b => x ≠ b ∧ ¬ G.Adj x b)
  ∀ x, (∑ a ∈ G.neighborFinset x, ∑ b ∈ T x a, (G.degree b - 1)) ≤
    ∑ a ∈ G.neighborFinset x, ∑ b ∈ T x a,
      ∑ c ∈ (G.neighborFinset b).erase a, (T b c).card := by
  intro T x
  refine sum_le_sum fun a _ => sum_le_sum fun b hb => ?_
  have hab := (G.mem_neighborFinset a b).mp (mem_filter.mp hb).1
  calc
    G.degree b - 1 = ∑ _c ∈ (G.neighborFinset b).erase a, 1 := by
      simp [card_erase_of_mem ((G.mem_neighborFinset b a).mpr hab.symm)]
    _ ≤ _ := by
      refine sum_le_sum fun c hc => ?_
      have hbc := (G.mem_neighborFinset b c).mp (mem_of_mem_erase hc)
      obtain ⟨y,hy,hyb,hnot⟩ := extend_edge hmin unique b c hbc
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨(G.mem_neighborFinset c y).mpr hy,
        hyb.symm,fun h => hnot h.symm⟩⟩

/-- Counting all choices of final edge gives a stronger bound when
the prefix has several extensions. In a triangle-free cubic graph it
gives 1 + 3·2·2·2 ≤ |V|. -/
theorem full_bound [Fintype V] [DecidableRel G.Adj]
    (unique : ∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) :
  let P := fun x y a b c => x ≠ y ∧ G.Adj x a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c y ∧
    x ≠ b ∧ y ≠ b ∧ a ≠ c ∧ ¬ G.Adj x b ∧ ¬ G.Adj y b
  let T := fun x a => (G.neighborFinset a).filter (fun b => x ≠ b ∧ ¬ G.Adj x b)
  (∀ x y a b c d e f, P x y a b c → P x y d e f → a = d ∧ b = e ∧ c = f) →
  ∀ x, 1 + (∑ a ∈ G.neighborFinset x, ∑ b ∈ T x a,
    ∑ c ∈ (G.neighborFinset b).erase a, (T b c).card) ≤ Fintype.card V := by
  intro P T huniq x
  let Z := (G.neighborFinset x).sigma fun a => (T x a).sigma fun b =>
    ((G.neighborFinset b).erase a).sigma fun c => T b c
  have valid : ∀ u ∈ Z, P x u.2.2.2 u.1 u.2.1 u.2.2.1 := by
    rintro ⟨a,b,c,y⟩ hu
    obtain ⟨ha,hbc⟩ := mem_sigma.mp hu
    obtain ⟨hb,hcy⟩ := mem_sigma.mp hbc
    obtain ⟨hc,hy⟩ := mem_sigma.mp hcy
    obtain ⟨hab,hxb,nxb⟩ := mem_filter.mp hb
    obtain ⟨hca,hbc⟩ := mem_erase.mp hc
    obtain ⟨hcy,hby,nby⟩ := mem_filter.mp hy
    have ha' := (G.mem_neighborFinset x a).mp ha
    have hb' := (G.mem_neighborFinset a b).mp hab
    have hc' := (G.mem_neighborFinset b c).mp hbc
    have hy' := (G.mem_neighborFinset c y).mp hcy
    change P x y a b c
    refine ⟨?_,ha',hb',hc',hy',hxb,hby.symm,hca.symm,nxb,fun h => nby h.symm⟩
    intro he
    have hxc : G.Adj x c := he.symm ▸ hy'.symm
    exact hca (unique x b c a hxb hxc hc' ha' hb'.symm)
  have hinj : Z.card ≤ ((univ : Finset V).erase x).card := by
    apply card_le_card_of_injOn (fun u => u.2.2.2)
    · intro u hu
      exact mem_erase.mpr ⟨(valid u hu).1.symm,mem_univ _⟩
    rintro ⟨a,b,c,y⟩ hu ⟨d,e,l,z⟩ hv he
    change y = z at he
    subst z
    have hu' : P x y a b c := valid _ hu
    have hv' : P x y d e l := valid _ hv
    obtain ⟨rfl,rfl,rfl⟩ := huniq _ _ _ _ _ _ _ _ hu' hv'
    rfl
  have hsize : Z.card = ∑ a ∈ G.neighborFinset x, ∑ b ∈ T x a,
      ∑ c ∈ (G.neighborFinset b).erase a, (T b c).card := by
    simp only [Z,card_sigma]
  rw [card_erase_of_mem (mem_univ x),card_univ,hsize] at hinj
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  omega

/-- The case with at most one four-step path of the specified kind for
each ordered pair, and the resulting local order restrictions. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) →
    let P := fun x y a b c => x ≠ y ∧ G.Adj x a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c y ∧
      x ≠ b ∧ y ≠ b ∧ a ≠ c ∧ ¬ G.Adj x b ∧ ¬ G.Adj y b
    let T := fun x a => (G.neighborFinset a).filter (fun b => x ≠ b ∧ ¬ G.Adj x b)
    (∀ x y a b c d e f, P x y a b c → P x y d e f → a = d ∧ b = e ∧ c = f) →
    (∀ x, 1 + (∑ a ∈ G.neighborFinset x, ∑ b ∈ T x a, (G.degree b - 1)) ≤ Fintype.card V) →
    (∀ x, 1 + (∑ a ∈ G.neighborFinset x, ∑ b ∈ T x a,
      ∑ c ∈ (G.neighborFinset b).erase a, (T b c).card) ≤ Fintype.card V) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- The case of a six-cycle reached by a forced first edge, where
the first-or-last-edge restriction holds globally. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) →
    let P := fun x y a b c => x ≠ y ∧ G.Adj x a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c y ∧
      x ≠ b ∧ y ≠ b ∧ a ≠ c ∧ ¬ G.Adj x b ∧ ¬ G.Adj y b
    (∀ x y, (∀ a b c d e f, P x y a b c → P x y d e f → a = d) ∨
            (∀ a b c d e f, P x y a b c → P x y d e f → c = f)) →
    (∃ x y a b c e f, P x y a b c ∧ P x y a e f ∧ c ≠ f ∧
      (∀ d g l, P x y d g l → d = a) ∧ ∃ w : G.Walk a a, w.IsCycle ∧ w.length = 6) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1.H1 := by
  intro h1 h2 V G _ _ hmin hcut hdegree
  by_cases hs : ∃ v : V, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = 4
  · obtain ⟨v,w,hc,hl⟩ := hs
    exact ⟨2,v,w,by decide,hc,hl⟩
  by_cases ho : ∃ v : V, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = 8
  · obtain ⟨v,w,hc,hl⟩ := ho
    exact ⟨3,v,w,by decide,hc,hl⟩
  have unique : ∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b := by
    intro x y a b hxy hxa hya hxb hyb
    by_contra hab
    exact hs ⟨x,square hxy hxa hya hxb hyb hab⟩
  obtain ⟨star,alt⟩ := path_alternative unique (fun v w hc hl => ho ⟨v,w,hc,hl⟩)
  rcases alt with hu|hb
  · have hfull := full_bound unique hu
    exact h1 V G hmin hcut hdegree unique hu
      (fun x => (Nat.add_le_add_left (prefix_bound hmin unique x) 1).trans (hfull x)) hfull
  exact h2 V G hmin hcut hdegree unique star hb

end OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R2
