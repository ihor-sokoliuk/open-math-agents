import OMAReductions.R_mo_364725_R1_H2_R2

/-! Elementary expansion and full completion below the stopping bound. -/
-- Credit: @ihor-sokoliuk
open OMA.S_mo_364725
open OMA.R_mo_364725_R1 (acyclic_free_pair)
open OMA.R_mo_364725_R1_H2_R2

private theorem elementary_expansion : OMA.R_mo_364725_R1_H2_R2.H1 := by
  intro n m X hn hX hd ha sk e ec missing u hu facets
  let f := insert u e
  let Y := insert f (insert e X)
  have fc : f.card = n+1 := by simp [f,hu,ec]
  have en : e.Nonempty := Finset.card_pos.mp (by omega)
  have sub : X ⊆ Y := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have ey : e ∈ Y := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have fy : f ∈ Y := Finset.mem_insert_self _ _
  have down {t : Finset (Fin m)} (tn : t.Nonempty) (tf : t ⊆ f) : t ∈ Y := by
    have tcard := Finset.card_le_card tf
    by_cases top : t.card = n+1
    · have eq := Finset.eq_of_subset_of_card_le tf (by omega)
      exact eq ▸ fy
    by_cases mid : t.card = n
    · by_cases te : t=e
      · exact te ▸ ey
      · exact sub (facets _ tf mid te)
    obtain ⟨r,tr,_,rc⟩ := Finset.exists_subsuperset_card_eq tf (show t.card ≤ n-1 by omega)
      (show n-1 ≤ f.card by omega)
    exact sub (hX.2 _ (sk _ rc) _ tn tr)
  refine ⟨sub,ey,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl|rest
    · exact Finset.insert_nonempty _ _
    rcases Finset.mem_insert.mp rest with rfl|old
    · exact en
    exact hX.1 _ old
  · intro s hs t tn ts
    rcases Finset.mem_insert.mp hs with rfl|rest
    · exact down tn ts
    rcases Finset.mem_insert.mp rest with rfl|old
    · exact down tn (ts.trans (Finset.subset_insert _ _))
    exact sub (hX.2 _ old _ tn ts)
  · obtain ⟨a,ax,ac⟩ := hd.1
    exact ⟨a,sub ax,ac⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with eq|rest
    · change t=f at eq; rw [eq,fc]
    rcases Finset.mem_insert.mp rest with eq|old
    · subst t; omega
    exact hd.2 _ old
  · exact acyclic_free_pair hX ha en missing hu (fun s hs sc ne => facets s hs (sc.trans ec) ne)

/-- Below the obstruction bound every missing face can be filled using one
elementary expansion per missing face. -/
theorem OMA.R_mo_364725_R1_H2_R2.small_deficit {m n : ℕ} (hn : 3 ≤ n)
    (X : Finset (Finset (Fin m))) (cx : IsComplex X) (dx : HasDim X n) (ax : Acyclic X)
    (sk : ∀ s : Finset (Fin m), s.card=n-1 → s ∈ X)
    (few : ((Finset.univ.powersetCard n \ X)).card < 2*(m-n)) :
    ∃ (Y : Finset (Finset (Fin m))) (L : List (Finset (Finset (Fin m)))),
      ((X::L).IsChain (fun P Q => ∃ (e : Finset (Fin m)) (u : Fin m),
        e.card=n ∧ e∉P ∧ u∉e ∧
        (∀ s : Finset (Fin m), s ⊆ insert u e → s.card=n → s≠e → s∈P) ∧
        Q=insert (insert u e) (insert e P))) ∧ L.getLastD X=Y ∧ L.length=((Finset.univ.powersetCard n \ X)).card ∧
      X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m), s.card=n → s∈Y := by
  obtain ⟨Y,L,path,last,length,xy,cy,dy,ay,full|⟨_,_,many⟩⟩ :=
    peel_to_core elementary_expansion hn X cx dx ax sk
  · have empty : (Finset.univ.powersetCard n \ Y)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨mem,absent⟩ := Finset.mem_sdiff.mp hs
      exact absent (full s (Finset.mem_powersetCard.mp mem).2)
    rw [empty,Finset.card_empty,Nat.add_zero] at length
    exact ⟨Y,L,path,last,length,xy,cy,dy,ay,full⟩
  · omega

theorem OMA.solution : OMA.R_mo_364725_R1_H2_R2.H1 := elementary_expansion
