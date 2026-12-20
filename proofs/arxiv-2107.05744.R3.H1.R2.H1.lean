import OMAReductions.R_arxiv_2107_05744_R3_H1_R2

-- Credit: @ihor-sokoliuk

open Finset OMA.S_arxiv_2107_05744
open OMA.R_arxiv_2107_05744_R3 (diff_inj mem_missing)

theorem OMA.solution : OMA.R_arxiv_2107_05744_R3_H1_R2.H1 := by
  intro p hp S hs a ha
  let Q := S ×ˢ S
  let δ := fun t : GroupPoints p × GroupPoints p => t.1 - t.2
  let D := S.offDiag.image δ
  let T := Dᶜ.erase 0
  let R := (Q ×ˢ Q).filter fun z => δ z.1 = a • δ z.2
  let F := univ.filter fun u : GroupPoints p => a • u ∈ D
  have hz : (0 : GroupPoints p) ∉ D :=
    mem_compl.mp ((mem_missing S _).mpr (Or.inl rfl))
  have hf : F.card = D.card := by
    refine card_bij (fun u _ => a • u) (fun _ h => (mem_filter.mp h).2) ?_ ?_
    · intro u _ v _ he
      simpa [inv_smul_smul₀ ha] using congrArg (fun w : GroupPoints p => a⁻¹ • w) he
    · intro v hv
      exact ⟨a⁻¹ • v,mem_filter.mpr ⟨mem_univ _,by rwa [smul_inv_smul₀ ha]⟩,smul_inv_smul₀ ha v⟩
  have hparts : (F.filter fun u => u ∈ D).card + (T.filter fun u => a • u ∈ D).card =
      S.offDiag.card := by
    have hp : (T.filter fun u => a • u ∈ D) = F.filter fun u => u ∉ D := by
      ext u
      simp only [T,F,mem_filter,mem_erase,mem_compl,mem_univ,true_and]
      constructor
      · exact fun h => ⟨h.2,h.1.2⟩
      · rintro ⟨hu,hnu⟩
        exact ⟨⟨fun h => hz (by simpa [h] using hu),hnu⟩,hu⟩
    rw [hp, card_filter_add_card_filter_not, hf]
    exact card_image_of_injOn (diff_inj S hs)
  have hdiag : (R.filter fun z => δ z.2 = 0).card = S.card ^ 2 := by
    let f := fun t : GroupPoints p × GroupPoints p => ((t.1,t.1),(t.2,t.2))
    have hi : Function.Injective f := by
      intro x y he
      exact Prod.ext (congrArg (fun z => z.1.1) he) (congrArg (fun z => z.2.1) he)
    have hsame : (R.filter fun z => δ z.2 = 0) = Q.image f := by
      ext ⟨⟨x,y⟩,z,w⟩
      simp only [R,Q,δ,mem_filter,mem_product,mem_image]
      constructor
      · rintro ⟨⟨⟨⟨hx,hy⟩,hz',hw⟩,he⟩,hzw⟩
        rw [hzw,smul_zero] at he
        have hxy := sub_eq_zero.mp he
        have hzw' := sub_eq_zero.mp hzw
        subst y w
        exact ⟨(x,z),⟨hx,hz'⟩,rfl⟩
      · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,he⟩
        change ((u,u),(v,v)) = ((x,y),(z,w)) at he
        obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := by simpa only [Prod.mk.injEq] using he
        simp [hu,hv]
    rw [hsame,card_image_of_injective _ hi,card_product,pow_two]
  have hoff : (R.filter fun z => ¬ δ z.2 = 0).card = (F.filter fun u => u ∈ D).card := by
    have valid (z) (h : z ∈ R.filter fun z => ¬ δ z.2 = 0) :
        z.1 ∈ S.offDiag ∧ z.2 ∈ S.offDiag ∧ δ z.1 = a • δ z.2 := by
      obtain ⟨hr,hne⟩ := mem_filter.mp h
      obtain ⟨hQ,he⟩ := mem_filter.mp hr
      obtain ⟨hu,hv⟩ := mem_product.mp hQ
      have hne' : δ z.1 ≠ 0 := by
        rw [he]
        exact smul_ne_zero ha hne
      exact ⟨mem_offDiag.mpr ⟨(mem_product.mp hu).1,(mem_product.mp hu).2,
        sub_ne_zero.mp hne'⟩,mem_offDiag.mpr ⟨(mem_product.mp hv).1,
        (mem_product.mp hv).2,sub_ne_zero.mp hne⟩,he⟩
    refine card_bij (fun z _ => δ z.2) ?_ ?_ ?_
    · intro z h
      obtain ⟨hu,hv,he⟩ := valid z h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨z.1,hu,he⟩⟩,
        mem_image.mpr ⟨z.2,hv,rfl⟩⟩
    · intro z h w k eq
      obtain ⟨hu,hv,he⟩ := valid z h
      obtain ⟨hx,hy,hf'⟩ := valid w k
      exact Prod.ext (diff_inj S hs hu hx (he.trans ((congrArg (a • ·) eq).trans hf'.symm)))
        (diff_inj S hs hv hy eq)
    · intro v h
      obtain ⟨hf',hv⟩ := mem_filter.mp h
      obtain ⟨x,hx,he⟩ := mem_image.mp (mem_filter.mp hf').2
      obtain ⟨y,hy,he'⟩ := mem_image.mp hv
      have hq (t) (ht : t ∈ S.offDiag) : t ∈ Q :=
        mem_product.mpr ⟨(mem_offDiag.mp ht).1,(mem_offDiag.mp ht).2.1⟩
      refine ⟨(x,y),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hq x hx,hq y hy⟩,
        he.trans (congrArg (a • ·) he'.symm)⟩,?_⟩,he'⟩
      exact sub_ne_zero.mpr (mem_offDiag.mp hy).2.2
  change R.card + (T.filter fun u => a • u ∈ D).card = S.card ^ 2 + S.offDiag.card
  have hc := card_filter_add_card_filter_not (s := R) (fun z => δ z.2 = 0)
  rw [hdiag,hoff] at hc
  omega
