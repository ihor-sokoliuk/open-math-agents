import OMAReductions.R_arxiv_2502_10152_R1_H2_R1

-- Credit: @ihor-sokoliuk
/-!
# Realizing the normalized planar distance data

Reflection places vertex zero at the pole. The orthogonal change in
the plane then uses vertex one, with no assumption about whether it
is antipodal to vertex zero.
-/

open OMA.R_arxiv_2502_10152_R1_H2_R1 OMA.S_arxiv_2502_10152
open scoped RealInnerProductSpace

theorem OMA.solution : OMA.R_arxiv_2502_10152_R1_H2_R1.H1 := by
  intro d pos
  obtain ⟨N,g,hN,hg,onto,pole,chord⟩ := chart
  constructor
  · rintro ⟨v,⟨inj,unit⟩,hd⟩
    let T : Space ≃ₗᵢ[ℝ] Space := Submodule.reflection (ℝ ∙ (v 0 - N))ᗮ
    have hT : T (v 0) = N := Submodule.reflection_sub ((unit 0).trans hN.symm)
    have each (i : Fin 7) : ∃ x y : ℝ, (i=0 → x=0 ∧ y=0) ∧
        (if i=0 then N else g x y) = T (v i) := by
      by_cases hi : i = 0
      · subst i
        exact ⟨0,0,fun _ => ⟨rfl,rfl⟩,by simp [hT]⟩
      have hn : T (v i) ≠ N := fun e => hi (inj (T.injective (e.trans hT.symm)))
      obtain ⟨x,y,hxy⟩ := onto _ ((T.norm_map _).trans (unit i)) hn
      exact ⟨x,y,fun h => (hi h).elim, by rwa [if_neg hi]⟩
    choose x y xy repr using each
    obtain ⟨hx,hy⟩ := xy 0 rfl
    apply ray_array d x y hx hy
    intro D F i j hij
    have h := pole_array N g pole chord x y hx hy i j hij
    change dist (if i=0 then N else g (x i) (y i)) (if j=0 then N else g (x j) (y j)) ^ 2 *
      (D i * D j) = 4 * F i j at h
    rw [repr i, repr j, T.dist_map] at h
    rw [hd i j hij]
    exact h
  · rintro ⟨X,Y,hx,hy,_,_,eq⟩
    let v : Configuration := fun i => if i=0 then N else g (X i) (Y i)
    have hd (i j : Fin 7) (hij : i ≠ j) : d i j = dist (v i) (v j)^2 := by
      have h := pole_array N g pole chord X Y hx hy i j hij
      have den (a : Fin 7) : 0 < 1 + X a ^ 2 + Y a ^ 2 := by positivity
      exact mul_right_cancel₀ (mul_pos (den i) (den j)).ne' ((eq i j hij).trans h.symm)
    refine ⟨v,⟨?_,?_⟩,hd⟩
    · intro i j he
      by_contra hne
      have h := pos i j hne
      rw [hd i j hne, he, dist_self] at h
      norm_num at h
    · intro i
      unfold v
      split
      · exact hN
      · exact hg _ _
