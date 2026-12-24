import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2_H2_R3_H2_R1

-- Credit: @ihor-sokoliuk

/-!
The tangent matrix indexing and action calculation adapt
CriticalReduction.bounded_of_witness in
reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.lean.
Computing the left kernel gives all three contractions simultaneously.
-/

private theorem tangent_duality {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℂ) :
    Function.Surjective M.mulVec ↔ ∀ v, M.vecMul v = 0 → v = 0 := by
  classical
  have hr : Function.Surjective M.mulVec ↔ M.rank = Fintype.card I := by
    change Function.Surjective M.mulVecLin ↔
      Module.finrank ℂ (LinearMap.range M.mulVecLin) = _
    constructor
    · intro h
      rw [LinearMap.range_eq_top.mpr h]
      simp
    · intro h
      apply LinearMap.range_eq_top.mp
      apply Submodule.eq_top_of_finrank_eq
      simpa using h
  rw [hr]
  constructor
  · intro h v hv
    have hi : Function.Injective M.vecMul := by
      rw [Matrix.vecMul_injective_iff, linearIndependent_iff_card_eq_finrank_span]
      exact h.symm.trans M.rank_eq_finrank_span_row
    exact hi (hv.trans (by simp))
  · intro h
    apply LinearIndependent.rank_matrix
    rw [← Matrix.vecMul_injective_iff]
    intro v w heq
    apply sub_eq_zero.mp
    apply h
    rw [Matrix.sub_vecMul]
    exact sub_eq_zero.mpr heq

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2_H2_R3_H2_R1.H1 := by
  classical
  intro a b c r x y z
  let I := Fin a × Fin b × Fin c
  let J := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
  let M : Matrix I J ℂ := fun (i,j,k) (t,s) =>
    match s with
    | .inl v => if v = i then y t j * z t k else 0
    | .inr (.inl v) => if v = j then x t i * z t k else 0
    | .inr (.inr v) => if v = k then x t i * y t j else 0
  let pack (u : Fin r → Fin a → ℂ) (v : Fin r → Fin b → ℂ) (w : Fin r → Fin c → ℂ) : J → ℂ :=
    fun (t,s) => s.elim (u t) (Sum.elim (v t) (w t))
  have action (q : J → ℂ) (i : Fin a) (j : Fin b) (k : Fin c) :
      M.mulVec q (i,j,k) = ∑ t : Fin r,
        (q (t,.inl i) * (y t j * z t k) + x t i * (q (t,.inr (.inl j)) * z t k) +
         x t i * (y t j * q (t,.inr (.inr k)))) := by
    change (∑ s : J, M (i,j,k) s * q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [M,ite_mul,Finset.sum_ite_eq']
    ring
  have first (V : I → ℂ) (t : Fin r) (i : Fin a) :
      M.vecMul V (t,.inl i) = ∑ j, ∑ k, V (i,j,k) * (y t j * z t k) := by
    change (∑ s : I, V s * M s (t,.inl i)) = _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [M, Fintype.sum_prod_type]
    · intro l _ hl
      simp [M, Ne.symm hl]
    · simp
  have second (V : I → ℂ) (t : Fin r) (j : Fin b) :
      M.vecMul V (t,.inr (.inl j)) = ∑ i, ∑ k, V (i,j,k) * (x t i * z t k) := by
    change (∑ s : I, V s * M s (t,.inr (.inl j))) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp [M]
    · intro l _ hl
      simp [M, Ne.symm hl]
    · simp
  have third (V : I → ℂ) (t : Fin r) (k : Fin c) :
      M.vecMul V (t,.inr (.inr k)) = ∑ i, ∑ j, V (i,j,k) * (x t i * y t j) := by
    change (∑ s : I, V s * M s (t,.inr (.inr k))) = _
    rw [Fintype.sum_prod_type]
    simp [M, Fintype.sum_prod_type, mul_ite]
  constructor
  · intro span A hA hB hC i j k
    have surj : Function.Surjective M.mulVec := by
      intro T
      obtain ⟨u,v,w,hu⟩ := span fun i j k => T (i,j,k)
      refine ⟨pack u v w, ?_⟩
      funext ⟨i,j,k⟩
      rw [action]
      exact (hu i j k).symm
    let V : I → ℂ := fun p => A p.1 p.2.1 p.2.2
    have hz : M.vecMul V = 0 := by
      funext ⟨t,s⟩
      rcases s with l | l | l
      · exact (first V t l).trans (hA t l)
      · exact (second V t l).trans (hB t l)
      · exact (third V t l).trans (hC t l)
    exact congrFun ((tangent_duality M).mp surj V hz) (i,j,k)
  · intro no T
    have surj : Function.Surjective M.mulVec := by
      apply (tangent_duality M).mpr
      intro V hV
      funext ⟨i,j,k⟩
      refine no (fun i j k => V (i,j,k)) ?_ ?_ ?_ i j k
      · intro t i
        exact (first V t i).symm.trans (congrFun hV (t,.inl i))
      · intro t j
        exact (second V t j).symm.trans (congrFun hV (t,.inr (.inl j)))
      · intro t k
        exact (third V t k).symm.trans (congrFun hV (t,.inr (.inr k)))
    obtain ⟨q,hq⟩ := surj (fun s => T s.1 s.2.1 s.2.2)
    refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)),
      fun t k => q (t,.inr (.inr k)), ?_⟩
    intro i j k
    exact (congrFun hq (i,j,k)).symm.trans (action q i j k)
