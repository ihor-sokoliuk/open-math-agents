import OMAReductions.R_opg_erdos_szekeres_conjecture_R3
import Mathlib

/-!
# Exchange obstructions for the integer Erdős–Szekeres problem

Credit: @ihor-sokoliuk

A bad quadruple is one failing the convex-position test. At the first failure
above seven, the preceding threshold gives many disjoint smaller polygons.
Against any such polygon the bad quadruples must pass packing tests
on full quadruples and traces, plus a Hall matching test on outside points.
-/

open Finset OMA.S_opg_erdos_szekeres_conjecture
open scoped Classical

namespace OMA.R_opg_erdos_szekeres_conjecture_R3_H2_R2

/-- Explicit base case on 33 lattice points. -/
def H1 : Prop :=
  ∀ Z : Finset (EuclideanSpace ℝ (Fin 2)), IsGeneralPosition Z →
    (∀ z ∈ Z, ∀ i, ∃ k : ℤ, z i = k) → Z.card = 33 →
    ∃ J ⊆ Z, J.card = 7 ∧ ∀ U ⊆ J, U.card = 4 → InConvexPosition U

/-- A disjoint packing whose union hits the whole family, with a rank bound. -/
def H2 : Prop :=
  ∀ {α : Type} [DecidableEq α] (F : Finset (Finset α)) (r : ℕ),
    (∀ U ∈ F, U.Nonempty ∧ U.card ≤ r) →
    ∃ P ⊆ F, (↑P : Set (Finset α)).PairwiseDisjoint id ∧
      (P.biUnion id).card ≤ r * P.card ∧ ∀ U ∈ F, ¬ Disjoint U (P.biUnion id)

/-- Rule out hereditary configurations with many disjoint polygons and
the following simultaneous restrictions on mixed bad quadruples.
The tests only use smaller polygons and incidences of bad quadruples. -/
def H3 : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∀ Z : Finset (EuclideanSpace ℝ (Fin 2)), IsGeneralPosition Z →
    (∀ z ∈ Z, ∀ i, ∃ k : ℤ, z i = k) → Z.card = 2^(n-2)+1 →
    (∀ A ⊆ Z, A.card = 2^(n-3)+1 →
      ∃ J ⊆ A, J.card = n-1 ∧ ∀ U ⊆ J, U.card = 4 → InConvexPosition U) →
    (∃ F : Finset (Finset (EuclideanSpace ℝ (Fin 2))),
      (∀ J ∈ F, J ⊆ Z ∧ J.card = n-1 ∧ ∀ U ⊆ J, U.card = 4 → InConvexPosition U) ∧
      (↑F : Set (Finset (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint id ∧
      2^(n-3)+1 ≤ (n-1) * F.card) →
    (∀ J ⊆ Z, J.card = n-1 → (∀ U ⊆ J, U.card = 4 → InConvexPosition U) →
      ∀ X ⊆ Z, Disjoint J X → (∀ U ⊆ X, U.card = 4 → InConvexPosition U) →
      (∀ R ⊆ J, ∃ P : Finset (Finset (EuclideanSpace ℝ (Fin 2))),
        (↑P : Set (Finset (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint id ∧
        X.card ≤ R.card + 3 * P.card ∧ ∀ V ∈ P, Disjoint V R ∧ V.Nonempty ∧ V.card ≤ 3 ∧
          ∃ U ⊆ J ∪ X, U.card = 4 ∧ ¬ InConvexPosition U ∧ U ∩ J = V) ∧
      (∃ B : Finset (Finset (EuclideanSpace ℝ (Fin 2))),
        (↑B : Set (Finset (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint id ∧
        X.card ≤ 4 * B.card ∧ ∀ U ∈ B, U ⊆ J ∪ X ∧ U.card = 4 ∧ ¬ InConvexPosition U) ∧
      (∃ f : ↥X → EuclideanSpace ℝ (Fin 2), Function.Injective f ∧
        ∀ x, f x ∈ J ∧ ∃ U ⊆ J ∪ X, U.card = 4 ∧ ¬ InConvexPosition U ∧
          x.val ∈ U ∧ f x ∈ U)) → False

variable {α : Type} [DecidableEq α]

/-- The exchange inequality for an arbitrary quadruple predicate.
Any transversal T may be removed from the enlarged set. -/
lemma exchange {Z J X : Finset α} (Q : Finset α → Prop)
    (hj : J ⊆ Z) (hx : X ⊆ Z) (hd : Disjoint J X)
    (hmax : ∀ A ⊆ Z, (∀ U ⊆ A, U.card = 4 → Q U) → A.card ≤ J.card)
    (T : Finset α) (ht : ∀ U ⊆ J ∪ X, U.card = 4 → ¬ Q U → ¬ Disjoint U T) :
    X.card ≤ T.card := by
  have h := hmax ((J ∪ X) \ T) (sdiff_subset.trans (union_subset hj hx)) (by
    intro U hu h4
    by_contra hb
    obtain ⟨x,hxU,hxT⟩ := not_disjoint_iff.mp (ht U (hu.trans sdiff_subset) h4 hb)
    exact (mem_sdiff.mp (hu hxU)).2 hxT)
  have hle := card_le_card_sdiff_add_card (s := J ∪ X) (t := T)
  rw [card_union_of_disjoint hd] at hle
  omega

/-- A bad quadruple has a nonempty trace of rank at most three when both
sides separately pass the four-point test. -/
lemma mixed {J X U : Finset α} (Q : Finset α → Prop)
    (hJ : ∀ W ⊆ J, W.card = 4 → Q W) (hX : ∀ W ⊆ X, W.card = 4 → Q W)
    (hu : U ⊆ J ∪ X) (h4 : U.card = 4) (hb : ¬ Q U) :
    (U ∩ J).Nonempty ∧ (U ∩ X).Nonempty ∧ (U ∩ J).card ≤ 3 := by
  have hj : ¬ U ⊆ J := fun h => hb (hJ U h h4)
  have hx : ¬ U ⊆ X := fun h => hb (hX U h h4)
  obtain ⟨a,ha,haj⟩ := not_subset.mp hj
  obtain ⟨b,he,hex⟩ := not_subset.mp hx
  have lt : U ∩ J ⊂ U := by
    refine ⟨inter_subset_left, fun h => haj (mem_inter.mp (h ha)).2⟩
  have hlt := card_lt_card lt
  exact ⟨⟨b,mem_inter.mpr ⟨he,(mem_union.mp (hu he)).resolve_right hex⟩⟩,
    ⟨a,mem_inter.mpr ⟨ha,(mem_union.mp (hu ha)).resolve_left haj⟩⟩,by omega⟩

/-- Pack traces on D while avoiding prescribed vertices R. The union of
these traces with R is a transversal of size at most |R| + r·|P|. -/
lemma pack_projection (hp : H2) {Z J X : Finset α} (Q : Finset α → Prop)
    (hj : J ⊆ Z) (hx : X ⊆ Z) (hd : Disjoint J X)
    (hmax : ∀ A ⊆ Z, (∀ U ⊆ A, U.card = 4 → Q U) → A.card ≤ J.card)
    (D R : Finset α) (r : ℕ)
    (hm : ∀ U ⊆ J ∪ X, U.card = 4 → ¬ Q U →
      (U ∩ D).Nonempty ∧ (U ∩ D).card ≤ r) :
    ∃ P : Finset (Finset α), (↑P : Set (Finset α)).PairwiseDisjoint id ∧
      X.card ≤ R.card + r * P.card ∧ ∀ V ∈ P, Disjoint V R ∧ V.Nonempty ∧ V.card ≤ r ∧
        ∃ U ⊆ J ∪ X, U.card = 4 ∧ ¬ Q U ∧ U ∩ D = V := by
  let F := D.powerset.filter fun V => Disjoint V R ∧
    ∃ U ⊆ J ∪ X, U.card = 4 ∧ ¬ Q U ∧ U ∩ D = V
  have hr : ∀ V ∈ F, V.Nonempty ∧ V.card ≤ r := by
    intro V hv
    obtain ⟨U,hu,h4,hb,rfl⟩ := (mem_filter.mp hv).2.2
    exact hm U hu h4 hb
  obtain ⟨P,hs,hdis,hcard,hit⟩ := hp F r hr
  refine ⟨P,hdis,?_,?_⟩
  · refine (exchange Q hj hx hd hmax (R ∪ P.biUnion id) ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left hcard _))
    intro U hu h4 hb hno
    have ht : U ∩ D ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, ?_, U,hu,h4,hb,rfl⟩
      exact disjoint_left.mpr fun x hxd hxR =>
        disjoint_left.mp hno (mem_inter.mp hxd).1 (mem_union_left _ hxR)
    apply hit _ ht
    exact disjoint_left.mpr fun x hxd hxP =>
      disjoint_left.mp hno (mem_inter.mp hxd).1 (mem_union_right _ hxP)
  · intro V hv
    obtain ⟨h1,h2⟩ := hr _ (hs hv)
    obtain ⟨h3,h4⟩ := (mem_filter.mp (hs hv)).2
    exact ⟨h3,h1,h2,h4⟩

/-- Hall's condition on all outside subsets follows from exchange:
the incident old vertices cover every bad quadruple of that subset. -/
lemma incidence {Z J X : Finset α} (Q : Finset α → Prop)
    (hj : J ⊆ Z) (hx : X ⊆ Z) (hd : Disjoint J X)
    (hmax : ∀ A ⊆ Z, (∀ U ⊆ A, U.card = 4 → Q U) → A.card ≤ J.card)
    (hJ : ∀ U ⊆ J, U.card = 4 → Q U) (hX : ∀ U ⊆ X, U.card = 4 → Q U) :
    ∃ f : ↥X → α, Function.Injective f ∧
      ∀ x, f x ∈ J ∧ ∃ U ⊆ J ∪ X, U.card = 4 ∧ ¬ Q U ∧ x.val ∈ U ∧ f x ∈ U := by
  let N := fun x : ↥X => J.filter fun y =>
    ∃ U ⊆ J ∪ X, U.card = 4 ∧ ¬ Q U ∧ x.val ∈ U ∧ y ∈ U
  have hHall : ∀ s : Finset ↥X, s.card ≤ (s.biUnion N).card := by
    intro s
    let Y := s.image Subtype.val
    have hy : Y ⊆ X := by
      intro x he
      obtain ⟨a,_,rfl⟩ := mem_image.mp he
      exact a.property
    have he : Y.card = s.card := card_image_of_injective _ Subtype.val_injective
    rw [← he]
    apply exchange Q hj (hy.trans hx) (hd.mono_right hy) hmax
    intro U hu h4 hb
    obtain ⟨⟨a,ha⟩,⟨b,hb'⟩,_⟩ :=
      mixed Q hJ (fun W hw => hX W (hw.trans hy)) hu h4 hb
    obtain ⟨haU,haj⟩ := mem_inter.mp ha
    obtain ⟨hbU,hby⟩ := mem_inter.mp hb'
    obtain ⟨x,hs,rfl⟩ := mem_image.mp hby
    refine not_disjoint_iff.mpr ⟨a,haU,mem_biUnion.mpr ⟨x,hs,mem_filter.mpr ?_⟩⟩
    exact ⟨haj,U,hu.trans (union_subset_union Subset.rfl hy),h4,hb,hbU,haU⟩
  obtain ⟨f,hf,hh⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hHall
  exact ⟨f,hf,fun x => mem_filter.mp (hh x)⟩

/-- If every m-set in Z contains a good k-set, a maximal disjoint
family of good k-sets leaves fewer than m points uncovered. -/
lemma many_polygons (hp : H2) (Z : Finset α) (m k : ℕ) (hk : 0 < k)
    (P : Finset α → Prop)
    (h : ∀ A ⊆ Z, A.card = m → ∃ J ⊆ A, J.card = k ∧ P J) :
    ∃ F : Finset (Finset α),
      (∀ J ∈ F, J ⊆ Z ∧ J.card = k ∧ P J) ∧
      (↑F : Set (Finset α)).PairwiseDisjoint id ∧
      Z.card < k * F.card + m := by
  let B := Z.powerset.filter fun J => J.card = k ∧ P J
  have hb : ∀ J ∈ B, J.Nonempty ∧ J.card ≤ k := by
    intro J hj
    have he := (mem_filter.mp hj).2.1
    exact ⟨card_pos.mp (he.symm ▸ hk),he.le⟩
  obtain ⟨F,hs,hd,hc,hit⟩ := hp B k hb
  refine ⟨F,?_,hd,?_⟩
  · intro J hj
    obtain ⟨hz,he⟩ := mem_filter.mp (hs hj)
    exact ⟨mem_powerset.mp hz,he⟩
  · have hle := card_le_card_sdiff_add_card (s := Z) (t := F.biUnion id)
    by_contra! hn
    obtain ⟨A,ha,hsize⟩ := exists_subset_card_eq (show m ≤ (Z \ F.biUnion id).card by omega)
    obtain ⟨J,hj,hk',hP⟩ := h A (ha.trans sdiff_subset) hsize
    have hm := hj.trans ha
    apply hit J (mem_filter.mpr ⟨mem_powerset.mpr (hm.trans sdiff_subset),hk',hP⟩)
    exact disjoint_left.mpr fun x hx => (mem_sdiff.mp (hm hx)).2

/-- In the full configuration we can also pack disjoint quadruples,
without projecting them to the old polygon. -/
lemma full_packing (hp : H2) {Z J X : Finset α} (Q : Finset α → Prop)
    (hj : J ⊆ Z) (hx : X ⊆ Z) (hd : Disjoint J X)
    (hmax : ∀ A ⊆ Z, (∀ U ⊆ A, U.card = 4 → Q U) → A.card ≤ J.card) :
    ∃ B : Finset (Finset α), (↑B : Set (Finset α)).PairwiseDisjoint id ∧
      X.card ≤ 4 * B.card ∧ ∀ U ∈ B, U ⊆ J ∪ X ∧ U.card = 4 ∧ ¬ Q U := by
  obtain ⟨B,hB,hb,h⟩ := pack_projection hp Q hj hx hd hmax (J ∪ X) ∅ 4 (by
    intro U hu h4 _
    rw [inter_eq_left.mpr hu]
    exact ⟨card_pos.mp (by omega), h4.le⟩)
  refine ⟨B,hB,by simpa using hb,?_⟩
  intro V hv
  obtain ⟨_,_,_,U,hu,h4,hbad,he⟩ := h _ hv
  rw [inter_eq_left.mpr hu] at he
  exact he ▸ (show U ⊆ J ∪ X ∧ U.card = 4 ∧ ¬ Q U from ⟨hu,h4,hbad⟩)

/-- The step uses the preceding threshold on *every* small subset
and then extracts the three simultaneous tests for each exchange. -/
theorem main : H1 → H2 → H3 → OMA.R_opg_erdos_szekeres_conjecture_R3.H2 := by
  intro base hp step n hn
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    intro Z gp hz hc
    have prev : ∀ A ⊆ Z, A.card = 2^(n+1-3)+1 →
        ∃ J ⊆ A, J.card = n+1-1 ∧ ∀ U ⊆ J, U.card = 4 → InConvexPosition U := by
      intro A ha hsize
      have gpa : IsGeneralPosition A :=
        fun a h b i c j => gp a (ha h) b (ha i) c (ha j)
      rw [show n+1-3 = n-2 by omega] at hsize
      rw [Nat.add_sub_cancel]
      exact ih A gpa (fun z h => hz z (ha h)) hsize
    by_contra hno
    apply step (n+1) (by omega) Z gp hz hc prev
    · obtain ⟨F,hF,hd,hbound⟩ := many_polygons hp Z (2^(n+1-3)+1) (n+1-1)
        (by omega) (fun J => ∀ U ⊆ J, U.card = 4 → InConvexPosition U) prev
      refine ⟨F,hF,hd,?_⟩
      rw [show n+1-2 = (n+1-3)+1 by omega,pow_succ] at hc
      omega
    intro J hj hjn hJ X hx hd hX
    have hmax : ∀ A ⊆ Z, (∀ U ⊆ A, U.card = 4 → InConvexPosition U) → A.card ≤ J.card := by
      intro A ha hA
      by_contra! hlt
      obtain ⟨B,hb,he⟩ := exists_subset_card_eq (show n+1 ≤ A.card by omega)
      exact hno ⟨B,hb.trans ha,he,fun U hu => hA U (hu.trans hb)⟩
    refine ⟨?_, full_packing hp InConvexPosition hj hx hd hmax,
      incidence InConvexPosition hj hx hd hmax hJ hX⟩
    intro R _
    exact pack_projection hp InConvexPosition hj hx hd hmax J R 3 (by
      intro U hu h4 hb
      obtain ⟨h,_,hle⟩ := mixed InConvexPosition hJ hX hu h4 hb
      exact ⟨h,hle⟩)

/-- No extra geometric assumption was introduced. From a good n-set,
remove one point and test the incidence condition on its singleton. -/
lemma necessary (h : OMA.R_opg_erdos_szekeres_conjecture_R3.H2) : H1 ∧ H3 := by
  refine ⟨h 7 le_rfl, ?_⟩
  intro n hn Z gp hz hc _ _ test
  obtain ⟨A,ha,he,hA⟩ := h n (by omega) Z gp hz hc
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have hs : A.erase x ⊆ A := erase_subset _ _
  have hsingle : ({x} : Finset _) ⊆ A := singleton_subset_iff.mpr hx
  obtain ⟨_,_,f,_,hf⟩ := test (A.erase x) (hs.trans ha)
    (by rw [card_erase_of_mem hx, he]) (fun U hu => hA U (hu.trans hs))
    {x} (hsingle.trans ha) (by simp) (fun U hu => hA U (hu.trans hsingle))
  obtain ⟨_,U,hu,h4,hb,_⟩ := hf ⟨x,by simp⟩
  exact hb (hA U (hu.trans (union_subset hs hsingle)) h4)

lemma equivalence (hp : H2) : OMA.R_opg_erdos_szekeres_conjecture_R3.H2 ↔ H1 ∧ H3 :=
  ⟨necessary, fun h => main h.1 hp h.2⟩

end OMA.R_opg_erdos_szekeres_conjecture_R3_H2_R2

