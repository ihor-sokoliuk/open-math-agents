import OMAReductions.R_mo_364725_R1

/-!
# Peeling missing facets of an acyclic complex

Extend across a simplex when precisely one of its facets is missing. The
remaining obstructions have many missing faces, and each of their ridges
is supported by a present face. The latter uses integral acyclicity.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_mo_364725_R1_H2_R2

open OMA.S_mo_364725
open OMA.R_mo_364725_R1 (acyclic_free_pair bd_unit_support bd_unit_insert bd_bd sgn_square)

/-- A single elementary expansion in arbitrary dimension. -/
def H1 : Prop := ∀ (n m : ℕ) (X : Finset (Finset (Fin m))), 3 ≤ n →
  IsComplex X → HasDim X n → Acyclic X →
  (∀ s : Finset (Fin m), s.card = n-1 → s ∈ X) →
  ∀ (e : Finset (Fin m)), e.card = n → e ∉ X → ∀ (u : Fin m), u ∉ e →
  (∀ s : Finset (Fin m), s ⊆ insert u e → s.card = n → s ≠ e → s ∈ X) →
  let Y := insert (insert u e) (insert e X)
  X ⊆ Y ∧ e ∈ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y

/-- Only blocked residual complexes with supported ridges and enough missing
facets still need an extension. -/
def H2 : Prop := ∀ (n m : ℕ) (X : Finset (Finset (Fin m))), 3 ≤ n →
  IsComplex X → HasDim X n → (∀ v : Fin m, {v} ∈ X) → Acyclic X →
  (∀ s : Finset (Fin m), s.card = n-1 → s ∈ X) →
  (∀ (e : Finset (Fin m)), e.card=n → e∉X → ∀ u : Fin m, u∉e →
      ∃ s : Finset (Fin m), s ⊆ insert u e ∧ s.card=n ∧ s≠e ∧ s∉X) → (∀ (e : Finset (Fin m)), e.card=n → e∉X → ∀ b ∈ e,
      ∃ u : Fin m, u∉e ∧ insert u (e.erase b)∈X) → 2*(m-n) ≤ ((Finset.univ.powersetCard n \ X)).card →
  ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
    ∀ s : Finset (Fin m), s.card = n → s ∈ Y

/-- Filling the oriented boundary of e in one lower degree forces a present
cofacet through every ridge of e. -/
theorem supported_of_acyclic {n m : ℕ} {X : Finset (Finset (Fin m))} (hn : 3 ≤ n)
    (ha : Acyclic X) (sk : ∀ s : Finset (Fin m), s.card=n-1 → s ∈ X) : (∀ (e : Finset (Fin m)), e.card=n → e∉X → ∀ b ∈ e,
      ∃ u : Fin m, u∉e ∧ insert u (e.erase b)∈X) := by
  intro e ec miss b be
  let unit : Finset (Fin m) → ℤ := fun s => if e=s then 1 else 0
  have chain : IsChain X (n-2) (bd unit) := by
    intro t ht
    have card := (bd_unit_support ht).2
    exact ⟨sk _ (by omega),by omega⟩
  obtain ⟨d,dc,de⟩ := ha _ _ chain (bd_bd unit)
  let r := e.erase b
  have br : b ∉ r := Finset.notMem_erase _ _
  have ins : insert b r=e := Finset.insert_erase be
  have val : bd unit r=sgn e b := by
    have h := bd_unit_insert r br
    rw [ins] at h
    exact h
  have nz : bd d r ≠ 0 := by
    rw [de,val]
    intro h
    have ss := sgn_square e b
    rw [h] at ss; norm_num at ss
  have ex : ∃ u ∈ Finset.univ \ r, d (insert u r) ≠ 0 := by
    by_contra! no
    apply nz
    unfold bd
    apply Finset.sum_eq_zero
    intro u hu
    rw [no u hu,mul_zero]
  obtain ⟨u,ur,ud⟩ := ex
  have old := (dc _ ud).1
  refine ⟨u,?_,old⟩
  intro ue
  by_cases ub : u=b
  · rw [ub,ins] at old; exact miss old
  · exact (Finset.mem_sdiff.mp ur).2 (Finset.mem_erase.mpr ⟨ub,ue⟩)

/-- Supported ridges force two missing facets which cannot both belong to
a single simplex on n+1 vertices. -/
theorem distant_blockers {n m : ℕ} {X : Finset (Finset (Fin m))} (hd : HasDim X n)
    (hb : (∀ (e : Finset (Fin m)), e.card=n → e∉X → ∀ u : Fin m, u∉e →
      ∃ s : Finset (Fin m), s ⊆ insert u e ∧ s.card=n ∧ s≠e ∧ s∉X)) (hs : (∀ (e : Finset (Fin m)), e.card=n → e∉X → ∀ b ∈ e,
      ∃ u : Fin m, u∉e ∧ insert u (e.erase b)∈X)) {e : Finset (Fin m)}
    (ec : e.card=n) (miss : e ∉ X) :
    ∃ t z : Finset (Fin m), t.card=n ∧ t ∉ X ∧ z.card=n ∧ z ∉ X ∧
      ∃ b w : Fin m, b≠w ∧ b∈z ∧ w∈z ∧ b∉t ∧ w∉t := by
  classical
  obtain ⟨top,_,tc⟩ := hd.1
  obtain ⟨u,_,ue⟩ := Finset.exists_mem_notMem_of_card_lt_card (show e.card < top.card by omega)
  obtain ⟨t,tu,tc',te,tm⟩ := hb e ec miss u ue
  have bhelp : ∃ b ∈ e, b ∉ t := by
    by_contra! no
    exact te (Finset.eq_of_subset_of_card_le no (by omega)).symm
  obtain ⟨b,be,bt⟩ := bhelp
  let r := e.erase b
  have ridgeCard : r.card+1=e.card := Finset.card_erase_add_one be
  have inscard (w : Fin m) (we : w ∉ e) : (insert w r).card=n := by
    have nr : w ∉ r := fun h => we (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem nr]; omega
  have sub_of_absent {d : Finset (Fin m)} {w : Fin m}
      (ds : d ⊆ insert w e) (absent : b ∉ d) : d ⊆ insert w r := by
    intro i hi
    rcases Finset.mem_insert.mp (ds hi) with eq|ie
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun eq => absent (eq ▸ hi),ie⟩)
  have tu' : t=insert u r := Finset.eq_of_subset_of_card_le (sub_of_absent tu bt)
    (by rw [inscard u ue,tc'])
  obtain ⟨w,we,old⟩ := hs e ec miss b be
  have wu : w≠u := by
    intro eq; subst w; rw [tu'] at tm; exact tm old
  have wt : w ∉ t := by
    intro wmem
    exact (Finset.mem_insert.mp (tu wmem)).elim wu we
  obtain ⟨z,zw,zc,ze,zm⟩ := hb e ec miss w we
  have bz : b ∈ z := by
    by_contra bz
    have eq : z=insert w r := Finset.eq_of_subset_of_card_le (sub_of_absent zw bz)
      (by rw [inscard w we,zc])
    exact zm (eq ▸ old)
  have wz : w ∈ z := by
    by_contra wz
    have se : z ⊆ e := fun i hi => (Finset.mem_insert.mp (zw hi)).resolve_left (fun eq => wz (eq ▸ hi))
    exact ze (Finset.eq_of_subset_of_card_le se (by omega))
  exact ⟨t,z,tc',tm,zc,zm,b,w,fun eq => we (eq ▸ be),bz,wz,bt,wt⟩

/-- A family consisting of a blocked face and one distinct missing neighbor
for each prescribed vertex outside it. -/
theorem neighbor_family {n m : ℕ} {X : Finset (Finset (Fin m))} (hb : (∀ (e : Finset (Fin m)), e.card=n → e∉X → ∀ u : Fin m, u∉e →
      ∃ s : Finset (Fin m), s ⊆ insert u e ∧ s.card=n ∧ s≠e ∧ s∉X))
    {e : Finset (Fin m)} (ec : e.card=n) (miss : e ∉ X)
    (U : Finset (Fin m)) (outside : ∀ u ∈ U, u ∉ e) :
    ∃ B : Finset (Finset (Fin m)), B ⊆ (Finset.univ.powersetCard n \ X) ∧ B.card=U.card+1 ∧
      ∀ s ∈ B, s=e ∨ ∃ u ∈ U, s ⊆ insert u e := by
  classical
  let M := (Finset.univ.powersetCard n \ X)
  have mem (s : Finset (Fin m)) : s ∈ M ↔ s.card=n ∧ s ∉ X := by simp [M]
  have sel (u : Fin m) (hu : u ∈ U) :
      ∃ s ∈ M.erase e, u ∈ s ∧ s ⊆ insert u e := by
    obtain ⟨s,sub,sc,ne,missing⟩ := hb e ec miss u (outside u hu)
    refine ⟨s,Finset.mem_erase.mpr ⟨ne,(mem _).mpr ⟨sc,missing⟩⟩,?_,sub⟩
    by_contra absent
    have se : s ⊆ e := fun _ hx =>
      (Finset.mem_insert.mp (sub hx)).resolve_left (fun eq => absent (eq ▸ hx))
    exact ne (Finset.eq_of_subset_of_card_le se (by omega))
  let F (u : Fin m) := if h : u ∈ U then (sel u h).choose else e
  have spec {u : Fin m} (h : u ∈ U) : F u ∈ M.erase e ∧ u ∈ F u ∧ F u ⊆ insert u e := by
    simpa [F,h] using (sel u h).choose_spec
  have inject : Set.InjOn F U := by
    intro u hu v hv eq
    have inside : u ∈ F v := eq ▸ (spec hu).2.1
    exact (Finset.mem_insert.mp ((spec hv).2.2 inside)).resolve_right (outside u hu)
  have fresh : e ∉ U.image F := by
    intro he
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp he
    exact (Finset.ne_of_mem_erase (spec hu).1) eq
  refine ⟨insert e (U.image F),?_,?_,?_⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl|hs
    · exact (mem _).mpr ⟨ec,miss⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_of_mem_erase (spec hu).1
  · rw [Finset.card_insert_of_notMem fresh,Finset.card_image_of_injOn inject]
  · intro s hs
    rcases Finset.mem_insert.mp hs with eq|hs
    · exact Or.inl eq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
    exact Or.inr ⟨u,hu,(spec hu).2.2⟩

/-- If a finite facet differs from z by at most one vertex, it retains
at least one of any two distinct marked vertices of z. -/
theorem retains_mark {m : ℕ} {s z : Finset (Fin m)} {b w u : Fin m}
    (bz : b ∈ z) (wz : w ∈ z) (bw : b≠w) (card : s.card=z.card)
    (sub : s ⊆ insert u z) : b∈s ∨ w∈s := by
  by_contra! none
  let r := (z.erase b).erase w
  have h1 := Finset.card_erase_add_one bz
  have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨bw.symm,wz⟩ : w ∈ z.erase b)
  have shrunk : s ⊆ insert u r := by
    intro i hi
    rcases Finset.mem_insert.mp (sub hi) with eq|iz
    · exact Finset.mem_insert.mpr (Or.inl eq)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun eq => none.2 (eq ▸ hi),
      Finset.mem_erase.mpr ⟨fun eq => none.1 (eq ▸ hi),iz⟩⟩)
  have h3 := Finset.card_le_card shrunk
  have h4 := Finset.card_insert_le u r
  dsimp [r] at h3 h4
  omega

/-- Two distant missing centers yield disjoint families totalling 2(m−n)
facets. Use all outside choices at z, and omit its two marks at t. -/
theorem double_bound {n m : ℕ} {X : Finset (Finset (Fin m))} (hd : HasDim X n)
    (hb : (∀ (e : Finset (Fin m)), e.card=n → e∉X → ∀ u : Fin m, u∉e →
      ∃ s : Finset (Fin m), s ⊆ insert u e ∧ s.card=n ∧ s≠e ∧ s∉X)) (hs : (∀ (e : Finset (Fin m)), e.card=n → e∉X → ∀ b ∈ e,
      ∃ u : Fin m, u∉e ∧ insert u (e.erase b)∈X)) {e : Finset (Fin m)}
    (ec : e.card=n) (miss : e ∉ X) : 2*(m-n) ≤ ((Finset.univ.powersetCard n \ X)).card := by
  classical
  obtain ⟨t,z,tc,tm,zc,zm,b,w,bw,bz,wz,bt,wt⟩ := distant_blockers hd hb hs ec miss
  let U := Finset.univ \ t
  let W := (U.erase b).erase w
  let V := Finset.univ \ z
  have ub : b ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,bt⟩
  have uw : w ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,wt⟩
  have uc : U.card=m-n := by simp [U,Finset.card_sdiff_of_subset,tc]
  have vc : V.card=m-n := by simp [V,Finset.card_sdiff_of_subset,zc]
  have c1 := Finset.card_erase_add_one ub
  have c2 : W.card+1=(U.erase b).card := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨bw.symm,uw⟩)
  have wu {i : Fin m} (iw : i ∈ W) : i ∈ U :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase iw)
  obtain ⟨A,am,ac,ap⟩ := neighbor_family hb tc tm W (fun _ iw => (Finset.mem_sdiff.mp (wu iw)).2)
  obtain ⟨B,bm,bc,bp⟩ := neighbor_family hb zc zm V (fun _ iv => (Finset.mem_sdiff.mp iv).2)
  have avoid {s : Finset (Fin m)} (sa : s ∈ A) : b ∉ s ∧ w ∉ s := by
    rcases ap _ sa with rfl|⟨u,uw',sub⟩
    · exact ⟨bt,wt⟩
    have unb := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase uw')
    have unw := Finset.ne_of_mem_erase uw'
    exact ⟨fun mem => unb ((Finset.mem_insert.mp (sub mem)).resolve_right bt).symm,
      fun mem => unw ((Finset.mem_insert.mp (sub mem)).resolve_right wt).symm⟩
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro s sa sb
    have no := avoid sa
    rcases bp _ sb with rfl|⟨u,_,su⟩
    · exact no.1 bz
    have c : s.card=n := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (bm sb)).1).2
    exact (retains_mark bz wz bw (c.trans zc.symm) su).elim no.1 no.2
  have sub : A ∪ B ⊆ (Finset.univ.powersetCard n \ X) := Finset.union_subset am bm
  have count := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at count
  omega

theorem missing_step {m n : ℕ} {e : Finset (Fin m)} {X : Finset (Finset (Fin m))}
    {u : Fin m} (ec : e.card=n) (ue : u ∉ e) :
    (Finset.univ.powersetCard n \ (insert (insert u e) (insert e X))) = ((Finset.univ.powersetCard n \ X)).erase e := by
  have fc : (insert u e).card=n+1 := by simp [ue,ec]
  ext s
  simp only [Finset.mem_sdiff,Finset.mem_powersetCard,Finset.subset_univ,true_and,
    Finset.mem_erase,Finset.mem_insert]
  constructor
  · rintro ⟨cs,no⟩
    exact ⟨fun eq => no (Or.inr (Or.inl eq)),cs,fun old => no (Or.inr (Or.inr old))⟩
  · rintro ⟨ne,cs,old⟩
    refine ⟨cs,?_⟩
    rintro (eq|eq|hx)
    · rw [eq,fc] at cs; omega
    · exact ne eq
    · exact old hx

/-- Every greedy sequence can be continued to a blocked or full extension.
The length is the exact number of missing facets that disappeared. -/
theorem peel_to_core (step : H1) {n m : ℕ} (hn : 3 ≤ n)
    (X : Finset (Finset (Fin m))) (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X)
    (sk : ∀ s : Finset (Fin m), s.card=n-1 → s ∈ X) :
    ∃ (Y : Finset (Finset (Fin m))) (L : List (Finset (Finset (Fin m)))), ((X::L).IsChain (fun P Q => ∃ (e : Finset (Fin m)) (u : Fin m),
        e.card=n ∧ e∉P ∧ u∉e ∧
        (∀ s : Finset (Fin m), s ⊆ insert u e → s.card=n → s≠e → s∈P) ∧
        Q=insert (insert u e) (insert e P))) ∧
      L.getLastD X=Y ∧ L.length+((Finset.univ.powersetCard n \ Y)).card=((Finset.univ.powersetCard n \ X)).card ∧
      X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ((∀ e : Finset (Fin m), e.card=n → e∈Y) ∨
        ((∀ (e : Finset (Fin m)), e.card=n → e∉Y → ∀ u : Fin m, u∉e →
      ∃ s : Finset (Fin m), s ⊆ insert u e ∧ s.card=n ∧ s≠e ∧ s∉Y) ∧ (∀ (e : Finset (Fin m)), e.card=n → e∉Y → ∀ b ∈ e,
      ∃ u : Fin m, u∉e ∧ insert u (e.erase b)∈Y) ∧ 2*(m-n) ≤ ((Finset.univ.powersetCard n \ Y)).card)) := by
  classical
  generalize count : ((Finset.univ.powersetCard n \ X)).card=K
  induction K using Nat.strong_induction_on generalizing X with
  | h K ih =>
    by_cases full : ∀ e : Finset (Fin m), e.card=n → e∈X
    · exact ⟨X,[],by simp,rfl,by simpa using count,Finset.Subset.rfl,hX,hd,ha,Or.inl full⟩
    by_cases stopped : (∀ (e : Finset (Fin m)), e.card=n → e∉X → ∀ u : Fin m, u∉e →
      ∃ s : Finset (Fin m), s ⊆ insert u e ∧ s.card=n ∧ s≠e ∧ s∉X)
    · push Not at full
      obtain ⟨e,ec,miss⟩ := full
      have support := supported_of_acyclic hn ha sk
      exact ⟨X,[],by simp,rfl,by simpa using count,Finset.Subset.rfl,hX,hd,ha,
        Or.inr ⟨stopped,support,double_bound hd stopped support ec miss⟩⟩
    push Not at stopped
    obtain ⟨e,ec,miss,u,ue,facets⟩ := stopped
    let Z := insert (insert u e) (insert e X)
    obtain ⟨xz,_,cz,dz,az⟩ := step n m X hn hX hd ha sk e ec miss u ue facets
    have em : e ∈ (Finset.univ.powersetCard n \ X) := by simp [ec,miss]
    have dec : ((Finset.univ.powersetCard n \ Z)).card+1=((Finset.univ.powersetCard n \ X)).card := by
      rw [show (Finset.univ.powersetCard n \ Z)=((Finset.univ.powersetCard n \ X)).erase e from missing_step ec ue]
      exact Finset.card_erase_add_one em
    obtain ⟨Y,L,path,last,length,zy,cy,dy,ay,finish⟩ :=
      ih ((Finset.univ.powersetCard n \ Z)).card (by omega) Z cz dz az (fun _ hs => xz (sk _ hs)) rfl
    refine ⟨Y,Z::L,List.isChain_cons_cons.mpr ⟨⟨e,u,ec,miss,ue,facets,rfl⟩,path⟩,?_,?_,
      xz.trans zy,cy,dy,ay,finish⟩
    · simpa only [List.getLastD_cons] using last
    · simp only [List.length_cons]; omega

theorem main : H1 → H2 → OMA.R_mo_364725_R1.H2 := by
  intro step core n m X hn hX hd hv ha sk
  obtain ⟨Y,_,_,_,_,xy,cy,dy,ay,full|⟨stalled,support,count⟩⟩ := peel_to_core step hn X hX hd ha sk
  · exact ⟨Y,xy,cy,dy,ay,full⟩
  obtain ⟨W,yw,cw,dw,aw,sw⟩ := core n m Y hn cy dy (fun v => xy (hv v)) ay
    (fun _ hs => xy (sk _ hs)) stalled support count
  exact ⟨W,xy.trans yw,cw,dw,aw,sw⟩

end OMA.R_mo_364725_R1_H2_R2
