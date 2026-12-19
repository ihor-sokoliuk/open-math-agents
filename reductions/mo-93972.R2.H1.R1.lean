import OMAReductions.R_mo_93972_R2

/-!
# Completing partial colorings by reserving pairs

A block starts with three points of each color and one undecided pair.
Each row chooses a preferred color. We use a Hall argument with one
representative for each additional agreement required by the row.
-/

namespace OMA.R_mo_93972_R2_H1_R1
open Finset
open scoped Classical

section Reservation
variable {I B : Type} [DecidableEq B] [DecidableEq I]

/-- Reserve distinct unprotected blocks for a collection of threshold
constraints, keeping the old orientation on the protected blocks F. -/
theorem reserve (S : Finset I) (F : Finset B) (W : I → Finset B) (d : I → ℕ)
    (wish : I → B → Bool) (old : B → Bool)
    (cap : ∀ L ⊆ S, ∑ i ∈ L, d i ≤ (L.biUnion W \ F).card) :
    ∃ c : B → Bool, (∀ b ∈ F, c b = old b) ∧
      ∀ i ∈ S, d i ≤ ((W i).filter fun b => c b = wish i b).card := by
  let R : Finset (Σ _ : I, ℕ) := S.sigma (fun i => range (d i))
  let t := fun x : ↥R => W x.1.1 \ F
  have hall : ∀ A : Finset ↥R, A.card ≤ (A.biUnion t).card := by
    intro A
    let L := A.image (fun x => x.1.1)
    have sub : L ⊆ S := by
      rintro _ h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact (mem_sigma.mp x.property).1
    have le : A.card ≤ ∑ i ∈ L, d i := by
      have inc : A.image Subtype.val ⊆ L.sigma (fun i => range (d i)) := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact mem_sigma.mpr ⟨mem_image_of_mem _ hy,(mem_sigma.mp y.property).2⟩
      have h := card_le_card inc
      simpa only [card_image_of_injective _ Subtype.val_injective,card_sigma,card_range] using h
    refine le.trans ((cap L sub).trans (card_le_card ?_))
    intro b hb
    obtain ⟨h,free⟩ := mem_sdiff.mp hb
    obtain ⟨i,hi,hb⟩ := mem_biUnion.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨x,hx,mem_sdiff.mpr ⟨hb,free⟩⟩
  obtain ⟨f,inj,good⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let c := fun b => if h : ∃ x, f x = b then wish (Classical.choose h).1.1 b else old b
  refine ⟨c,?_,?_⟩
  · intro b hb
    have h : ¬ ∃ x, f x = b := by
      rintro ⟨x,rfl⟩
      exact (mem_sdiff.mp (good x)).2 hb
    unfold c
    rw [dif_neg h]
  · intro i hi
    let slot := fun j : Fin (d i) =>
      (⟨⟨i,j.val⟩,mem_sigma.mpr ⟨hi,mem_range.mpr j.isLt⟩⟩ : ↥R)
    have sinj : Function.Injective (fun j => f (slot j)) := by
      intro j k he
      have h := congrArg (fun x : ↥R => x.val.2) (inj he)
      exact Fin.ext h
    have inc : univ.image (fun j => f (slot j)) ⊆ (W i).filter (fun b => c b = wish i b) := by
      intro b hb
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      refine mem_filter.mpr ⟨(mem_sdiff.mp (good (slot j))).1,?_⟩
      have h : ∃ x, f x = f (slot j) := ⟨slot j,rfl⟩
      unfold c
      rw [dif_pos h,inj (Classical.choose_spec h)]
    have h := card_le_card inc
    rwa [card_image_of_injective _ sinj,card_univ,Fintype.card_fin] at h

/-- A minimal inconsistent family must have strictly more residual demand
than exclusive blocks on every nonempty subfamily. -/
theorem obstruction [Fintype I] (W : I → Finset B) (d : I → ℕ)
    (wish : I → B → Bool)
    (bad : ¬ ∃ c : B → Bool, ∀ i, d i ≤ ((W i).filter fun b => c b = wish i b).card) :
    ∃ K : Finset I, K.Nonempty ∧
      (¬ ∃ c : B → Bool, ∀ i ∈ K, d i ≤ ((W i).filter fun b => c b = wish i b).card) ∧
      (∀ J ⊆ K, J ≠ K →
        (K.biUnion W \ J.biUnion W).card < ∑ i ∈ K \ J, d i) ∧
      ∀ J ⊆ K, J.Nonempty → J ≠ K →
        ∃ i ∈ J, ∃ j ∈ K \ J, ∃ b ∈ W i ∩ W j, wish i b ≠ wish j b := by
  let fails := fun K : Finset I => ¬ ∃ c : B → Bool,
    ∀ i ∈ K, d i ≤ ((W i).filter fun b => c b = wish i b).card
  have fe : (univ.filter fails).Nonempty :=
    ⟨univ,mem_filter.mpr ⟨mem_univ _,fun ⟨c,h⟩ => bad ⟨c,fun i => h i (mem_univ _)⟩⟩⟩
  obtain ⟨K,hK,small⟩ := exists_min_image _ card fe
  have hf : fails K := (mem_filter.mp hK).2
  have kne : K.Nonempty := by
    by_contra! he
    exact hf ⟨fun _ => false,by simp [he]⟩
  have satSub (U : Finset I) (uk : U ⊆ K) (ne : U ≠ K) :
      ∃ c : B → Bool, ∀ i ∈ U, d i ≤ ((W i).filter fun b => c b = wish i b).card := by
    by_contra hu
    have ss : U ⊂ K := ⟨uk,fun ku => ne (Subset.antisymm uk ku)⟩
    exact (not_le_of_gt (card_lt_card ss)) (small U (mem_filter.mpr ⟨mem_univ _,hu⟩))
  have conflict : ∀ J ⊆ K, J.Nonempty → J ≠ K →
      ∃ i ∈ J, ∃ j ∈ K \ J, ∃ b ∈ W i ∩ W j, wish i b ≠ wish j b := by
    intro J sub ne smallJ
    obtain ⟨x,hx⟩ := ne
    have smallF : K \ J ≠ K := by
      intro h
      have e : x ∈ K \ J := h.symm ▸ sub hx
      exact (mem_sdiff.mp e).2 hx
    obtain ⟨u,hu⟩ := satSub J sub smallJ
    obtain ⟨v,hv⟩ := satSub (K \ J) sdiff_subset smallF
    by_contra! no
    let left := fun b => ∃ i ∈ J, b ∈ W i ∧ u b = wish i b
    let c := fun b => if left b then u b else v b
    apply hf
    refine ⟨c,?_⟩
    intro j hj
    by_cases h : j ∈ J
    · apply (hu j h).trans
      apply card_le_card
      intro b hb
      obtain ⟨bw,he⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨bw,by unfold c; rw [if_pos (show left b from ⟨j,h,bw,he⟩),he]⟩
    · have hj' := mem_sdiff.mpr ⟨hj,h⟩
      apply (hv j hj').trans
      apply card_le_card
      intro b hb
      obtain ⟨bw,he⟩ := mem_filter.mp hb
      refine mem_filter.mpr ⟨bw,?_⟩
      unfold c
      split_ifs with hl
      · obtain ⟨i,hi,bi,ei⟩ := hl
        exact ei.trans (no i hi j hj' b (mem_inter.mpr ⟨bi,bw⟩))
      · exact he
  refine ⟨K,kne,hf,?_,conflict⟩
  intro J sub ne
  by_contra! h
  let N := fun U : Finset I => U.biUnion W
  let pool := K.powerset.filter (fun J => J ≠ K ∧ ∑ i ∈ K \ J, d i ≤ (N K \ N J).card)
  obtain ⟨M,hm,maxi⟩ := exists_max_image pool card
    ⟨J,mem_filter.mpr ⟨mem_powerset.mpr sub,ne,h⟩⟩
  obtain ⟨hm,mne,slack⟩ := mem_filter.mp hm
  have mk := mem_powerset.mp hm
  obtain ⟨old,ho⟩ := satSub M mk mne
  have cap : ∀ L ⊆ K \ M, ∑ i ∈ L, d i ≤ (L.biUnion W \ N M).card := by
    intro L hl
    by_contra! short
    have lk : L ⊆ K := hl.trans sdiff_subset
    have lm : Disjoint L M := disjoint_left.mpr (fun _ hi => (mem_sdiff.mp (hl hi)).2)
    have incl : M ∪ L ⊆ K := union_subset mk lk
    have nb : N M ⊆ N K := by
      intro b hb
      obtain ⟨i,hi,hbi⟩ := mem_biUnion.mp hb
      exact mem_biUnion.mpr ⟨i,mk hi,hbi⟩
    have outside : N L \ N M ⊆ N K \ N M := by
      intro b hb
      obtain ⟨hu,hv⟩ := mem_sdiff.mp hb
      obtain ⟨i,hi,hbi⟩ := mem_biUnion.mp hu
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,lk hi,hbi⟩,hv⟩
    have rem : (N K \ N M) \ (N L \ N M) = N K \ N (M ∪ L) := by
      unfold N
      rw [union_biUnion]
      ext
      simp only [mem_sdiff,mem_union]
      tauto
    have ids : (K \ M) \ L = K \ (M ∪ L) := by ext; simp; tauto
    have ca := card_sdiff_add_card_eq_card outside
    rw [rem] at ca
    have sm := sum_sdiff hl (f := d)
    rw [ids] at sm
    change (N L \ N M).card < _ at short
    have strict : ∑ i ∈ K \ (M ∪ L), d i < (N K \ N (M ∪ L)).card := by omega
    have neq : M ∪ L ≠ K := by intro he; rw [he] at strict; simp at strict
    have hmax := maxi (M ∪ L) (mem_filter.mpr ⟨mem_powerset.mpr incl,neq,strict.le⟩)
    rw [card_union_of_disjoint lm.symm] at hmax
    have z : L = ∅ := card_eq_zero.mp (by omega)
    simp [z] at short
  obtain ⟨c,hc,ok⟩ := reserve (K \ M) (N M) W d wish old cap
  apply hf
  refine ⟨c,?_⟩
  intro i hi
  by_cases hmi : i ∈ M
  · have eq : (W i).filter (fun b => c b = wish i b) =
        (W i).filter (fun b => old b = wish i b) := by
      apply filter_congr
      intro b hb
      rw [hc b (mem_biUnion.mpr ⟨i,hmi,hb⟩)]
    rw [eq]
    exact ho i hmi
  · exact ok i (mem_sdiff.mpr ⟨hi,hmi⟩)

end Reservation
/-- For a fixed row, a flexible point prescribes one orientation of
its block. Injectivity of the block labels makes that prescription
unambiguous. The count is exact for every orientation. -/
theorem agreements {B : Type} [DecidableEq B] (T : Finset (B × Fin 8))
    (inj : Set.InjOn Prod.fst (↑T : Set (B × Fin 8)))
    (a : B → Bool → Finset (Fin 8)) (s : Bool) :
    let vote := fun (x : B × Fin 8) (t : Bool) => decide (x.2 ∈ a x.1 t)
    let F := T.filter fun x => vote x true ≠ vote x false
    let W := F.image Prod.fst
    let fixed := T.filter fun x => vote x true = s ∧ vote x false = s
    let wish := fun b : B => decide (∃ x ∈ T, x.1 = b ∧ vote x true = s)
    ∀ c : B → Bool, (T.filter fun x => vote x (c x.1) = s).card =
        fixed.card + (W.filter fun b => c b = wish b).card := by
  intro vote F W fixed wish c
  have eq (x : B × Fin 8) (hx : x ∈ T) :
      wish x.1 = decide (vote x true = s) := by
    unfold wish
    have e : (∃ y ∈ T, y.1 = x.1 ∧ vote y true = s) ↔ vote x true = s := by
      constructor
      · rintro ⟨y,hy,he,hs⟩
        rwa [← inj hy hx he]
      · exact fun h => ⟨x,hx,rfl,h⟩
    simp only [e]
  have count : (W.filter fun b => c b = wish b).card =
      (F.filter fun x => c x.1 = wish x.1).card := by
    unfold W
    rw [filter_image]
    apply card_image_of_injOn
    intro x hx y hy
    exact inj (mem_filter.mp (mem_filter.mp hx).1).1 (mem_filter.mp (mem_filter.mp hy).1).1
  rw [count]
  unfold F fixed
  rw [filter_filter]
  simp only [card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [eq x hx]
  cases c x.1 <;> cases vote x true <;> cases vote x false <;> cases s <;> simp

/-- A strict bottleneck has at least two rows when each individual
request is feasible, and excludes any already settled row. -/
theorem proper {I B : Type} [Fintype I] [DecidableEq I] [DecidableEq B]
    (W : I → Finset B) (d : I → ℕ) (feas : ∀ i, d i ≤ (W i).card)
    (settled : Nonempty I → ∃ i, d i = 0) {K : Finset I} (ne : K.Nonempty)
    (cut : ∀ J ⊆ K, J ≠ K → (K.biUnion W \ J.biUnion W).card < ∑ i ∈ K \ J, d i) :
    2 ≤ K.card ∧ K ≠ univ := by
  constructor
  · by_contra! h
    have one : K.card = 1 := by have := card_pos.mpr ne; omega
    obtain ⟨i,hk⟩ := card_eq_one.mp one
    have hh := cut ∅ (empty_subset _) ne.ne_empty.symm
    rw [hk] at hh
    simpa using (not_lt_of_ge (feas i)) (by simpa using hh)
  · intro e
    obtain ⟨k,_⟩ := ne
    obtain ⟨i,hi⟩ := settled ⟨k⟩
    have ik : i ∈ K := by rw [e]; exact mem_univ _
    have lt := cut (K.erase i) (erase_subset _ _) (fun he => notMem_erase i K (he.symm ▸ ik))
    have he : K \ K.erase i = {i} := by ext; simp; grind
    rw [he,sum_singleton,hi] at lt
    omega

/-- Each block has two possible four-sets with three common points.
Each row can individually reach six in its preferred color, and if
there are any rows at least one already has six guaranteed. -/
def H1 : Prop := ∀ (B I : Type) [Fintype B] [Fintype I] [DecidableEq B]
      (T : I → Finset (B × Fin 8)),
    (∀ i, (T i).card = 9) →
    (∀ i, Set.InjOn Prod.fst (↑(T i) : Set (B × Fin 8))) →
    (∀ p : B × Fin 8, (univ.filter (fun i => p ∈ T i)).card = 2) →
    (∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) →
    let vote := fun (a : B → Bool → Finset (Fin 8)) (x : B × Fin 8) (t : Bool) =>
      decide (x.2 ∈ a x.1 t)
    let W := fun a i => ((T i).filter fun x => vote a x true ≠ vote a x false).image Prod.fst
    let d := fun a (s : I → Bool) i =>
      6 - ((T i).filter fun x => vote a x true = s i ∧ vote a x false = s i).card
    let weak := fun (a : B → Bool → Finset (Fin 8)) (s : I → Bool) =>
      (∀ b t, (a b t).card = 4) ∧ (∀ b, (a b true ∩ a b false).card = 3) ∧
      (∀ i, d a s i ≤ (W a i).card) ∧ (Nonempty I → ∃ i, d a s i = 0)
    ∃ a s, weak a s

/-- Only instances in which every weak template has a strict bottleneck
remain. Find a template permitting separate completions on the proper
bottlenecks. These local completions may depend on the subset K. -/
def H2 : Prop := ∀ (B I : Type) [Fintype B] [Fintype I] [DecidableEq B]
      (T : I → Finset (B × Fin 8)),
    (∀ i, (T i).card = 9) →
    (∀ i, Set.InjOn Prod.fst (↑(T i) : Set (B × Fin 8))) →
    (∀ p : B × Fin 8, (univ.filter (fun i => p ∈ T i)).card = 2) →
    (∀ i j, i ≠ j → (T i ∩ T j).card ≤ 1) →
    let vote := fun (a : B → Bool → Finset (Fin 8)) (x : B × Fin 8) (t : Bool) =>
      decide (x.2 ∈ a x.1 t)
    let W := fun a i => ((T i).filter fun x => vote a x true ≠ vote a x false).image Prod.fst
    let d := fun a (s : I → Bool) i =>
      6 - ((T i).filter fun x => vote a x true = s i ∧ vote a x false = s i).card
    let weak := fun (a : B → Bool → Finset (Fin 8)) (s : I → Bool) =>
      (∀ b t, (a b t).card = 4) ∧ (∀ b, (a b true ∩ a b false).card = 3) ∧
      (∀ i, d a s i ≤ (W a i).card) ∧ (Nonempty I → ∃ i, d a s i = 0)
    let wish := fun a (s : I → Bool) i (b : B) =>
      decide (∃ x ∈ T i, x.1 = b ∧ vote a x true = s i)
    let tight := fun a s (K : Finset I) =>
      2 ≤ K.card ∧ K ≠ univ ∧
      (∀ J ⊆ K, J ≠ K →
        (K.biUnion (W a) \ J.biUnion (W a)).card < ∑ i ∈ K \ J, d a s i) ∧
      ∀ J ⊆ K, J.Nonempty → J ≠ K →
        ∃ i ∈ J, ∃ j ∈ K \ J, ∃ b ∈ W a i ∩ W a j, wish a s i b ≠ wish a s j b
    (∃ a s, weak a s) →
    (∀ a s, weak a s → ∃ K, tight a s K) →
    ∃ a s, weak a s ∧ ∀ K, tight a s K → ∃ c : B → Bool, ∀ i ∈ K,
      6 ≤ ((T i).filter fun x => vote a x (c x.1) = s i).card


/-- The local completion hypothesis is used only when no weak template
escapes the strict inequalities. -/
theorem main : H1 → H2 → OMA.R_mo_93972_R2.H1 := by
  intro h1 h2 B I _ _ _ T cardT inj uses linear
  classical
  let vote := fun (a : B → Bool → Finset (Fin 8)) (x : B × Fin 8) (t : Bool) =>
    decide (x.2 ∈ a x.1 t)
  let W := fun a i => ((T i).filter fun x => vote a x true ≠ vote a x false).image Prod.fst
  let d := fun a (s : I → Bool) i =>
    6 - ((T i).filter fun x => vote a x true = s i ∧ vote a x false = s i).card
  let weak := fun (a : B → Bool → Finset (Fin 8)) (s : I → Bool) =>
    (∀ b t, (a b t).card = 4) ∧ (∀ b, (a b true ∩ a b false).card = 3) ∧
    (∀ i, d a s i ≤ (W a i).card) ∧ (Nonempty I → ∃ i, d a s i = 0)
  let wish := fun a (s : I → Bool) i (b : B) =>
    decide (∃ x ∈ T i, x.1 = b ∧ vote a x true = s i)
  let tight := fun a s (K : Finset I) =>
    2 ≤ K.card ∧ K ≠ univ ∧
    (∀ J ⊆ K, J ≠ K →
      (K.biUnion (W a) \ J.biUnion (W a)).card < ∑ i ∈ K \ J, d a s i) ∧
    ∀ J ⊆ K, J.Nonempty → J ≠ K →
      ∃ i ∈ J, ∃ j ∈ K \ J, ∃ b ∈ W a i ∩ W a j, wish a s i b ≠ wish a s j b
  have init : ∃ a s, weak a s := h1 B I T cardT inj uses linear
  have localize : ∃ a s, weak a s ∧ ∀ K, tight a s K → ∃ c : B → Bool, ∀ i ∈ K,
      6 ≤ ((T i).filter fun x => vote a x (c x.1) = s i).card := by
    by_cases blocked : ∀ a s, weak a s → ∃ K, tight a s K
    · exact h2 B I T cardT inj uses linear init blocked
    push Not at blocked
    obtain ⟨a,s,ha,clear⟩ := blocked
    exact ⟨a,s,ha,fun K hk => (clear K hk).elim⟩
  obtain ⟨a,s,ha,short⟩ := localize
  have hw := fun i => agreements (T i) (inj i) a (s i)
  have eq (i : I) (c : B → Bool) :
      6 ≤ ((T i).filter fun x => vote a x (c x.1) = s i).card ↔
      d a s i ≤ ((W a i).filter fun b => c b = wish a s i b).card := by
    have h : ((T i).filter fun x => vote a x (c x.1) = s i).card =
        ((T i).filter fun x => vote a x true = s i ∧ vote a x false = s i).card +
        ((W a i).filter fun b => c b = wish a s i b).card := hw i c
    unfold d
    rw [h]
    omega
  have glob : ∃ c : B → Bool, ∀ i, d a s i ≤ ((W a i).filter fun b => c b = wish a s i b).card := by
    by_contra bad
    obtain ⟨K,ne,fail,cut,con⟩ := obstruction (W a) (d a s) (wish a s) bad
    obtain ⟨size,small⟩ := proper (W a) (d a s) ha.2.2.1 ha.2.2.2 ne cut
    obtain ⟨c,hc⟩ := short K ⟨size,small,cut,con⟩
    exact fail ⟨c,fun i hi => (eq i c).mp (hc i hi)⟩
  obtain ⟨c,hc⟩ := glob
  refine ⟨fun b => a b (c b),fun b => ha.1 b (c b),?_⟩
  intro i
  have win := (eq i c).mpr (hc i)
  have split := card_filter_add_card_filter_not
    (s := T i) (fun x => x.2 ∈ a x.1 (c x.1))
  rw [cardT i] at split
  change ((T i).filter (fun x => x.2 ∈ a x.1 (c x.1))).card ≤ 3 ∨
    ((T i).filter (fun x => x.2 ∉ a x.1 (c x.1))).card ≤ 3
  cases hs : s i
  · left
    simp only [vote,hs,decide_eq_false_iff_not] at win
    omega
  · right
    simp only [vote,hs,decide_eq_true_eq] at win
    omega

end OMA.R_mo_93972_R2_H1_R1
