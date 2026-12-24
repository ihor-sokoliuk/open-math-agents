import OMAReductions.R_arxiv_2205_09237_R1_H1_R1

-- Credit: @ihor-sokoliuk

/-! # An explicit barycentric proof of the finite Dowker equivalence -/

open scoped unitInterval

namespace OMA.Dowker

variable {α β : Type} {A : Set (α → ℝ)} {B : Set (β → ℝ)}

/-- Score a target by the largest input coordinate minus the largest
coordinate at a nonincident index, using zero at incident indices. The
maximum score occurs exactly at witnesses for the original support. -/
lemma scores [Finite α] [Finite β] (R : α → β → Prop)
    (hA : ∀ x, x ∈ A ↔ (∀ i, 0 ≤ x i) ∧ HasSum x 1 ∧ ∃ j, ∀ i, 0 < x i → R i j)
    (hB : ∀ y, y ∈ B ↔ (∀ j, 0 ≤ y j) ∧ HasSum y 1 ∧ ∃ i, ∀ j, 0 < y j → R i j) :
    ∃ f : C(A, B),
      (∀ (x : A) (j : β), (∀ i, 0 < x.val i → R i j) ↔
        ∀ k, (f x).val k ≤ (f x).val j) ∧
      (∀ (x : A) (i : α), (∀ k, x.val k ≤ x.val i) →
        ∀ j, 0 < (f x).val j → R i j) := by
  classical
  rcases isEmpty_or_nonempty A with h | ha
  · exact ⟨⟨fun x => isEmptyElim x, continuous_of_const (fun x => isEmptyElim x)⟩,
      fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  obtain ⟨a⟩ := ha
  obtain ⟨i₀, _⟩ := R_arxiv_2205_09237_R1_H1_R1.positive_support
    ((hA _).mp a.property).1 ((hA _).mp a.property).2.1
  have : Nonempty α := ⟨i₀⟩
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  let M := fun x : A => Finset.univ.sup' Finset.univ_nonempty x.val
  let u := fun (j : β) (i : α) (x : A) => if R i j then (0 : ℝ) else x.val i
  let D := fun (j : β) (x : A) => Finset.univ.sup' Finset.univ_nonempty (fun i => u j i x)
  let w := fun (x : A) (j : β) => M x - D j x
  let Z := fun x : A => ∑ j, w x j
  have data (x : A) := (hA _).mp x.property
  have hmax (x : A) (i : α) : x.val i ≤ M x := Finset.le_sup' _ (Finset.mem_univ i)
  have att (x : A) : ∃ i, M x = x.val i := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x.val
    exact ⟨i, hi⟩
  have pos (x : A) : 0 < M x := by
    obtain ⟨i, hi⟩ := R_arxiv_2205_09237_R1_H1_R1.positive_support
      (data x).1 (data x).2.1
    exact lt_of_lt_of_le hi (hmax x i)
  have low (x : A) (j : β) : 0 ≤ D j x := by
    apply le_trans _ (Finset.le_sup' (fun i => u j i x) (Finset.mem_univ i₀))
    unfold u
    split
    · exact le_rfl
    · exact (data x).1 i₀
  have nn (x : A) (j : β) : 0 ≤ w x j := by
    apply sub_nonneg.mpr
    apply Finset.sup'_le
    intro i _
    unfold u
    split
    · exact (pos x).le
    · exact hmax x i
  have zero (x : A) (j : β) : (∀ i, 0 < x.val i → R i j) ↔ D j x = 0 := by
    constructor
    · intro hj
      apply le_antisymm _ (low x j)
      apply Finset.sup'_le
      intro i _
      unfold u
      split
      · exact le_rfl
      next hn => exact le_of_not_gt (fun hp => hn (hj i hp))
    · intro hd i hi
      by_contra hn
      have hl : u j i x ≤ D j x := Finset.le_sup' (fun k => u j k x) (Finset.mem_univ i)
      rw [hd, show u j i x = x.val i by simp [u, hn]] at hl
      exact hi.not_ge hl
  have full (x : A) : ∃ j, D j x = 0 := by
    obtain ⟨j, hj⟩ := (data x).2.2
    exact ⟨j, (zero x j).mp hj⟩
  have denom (x : A) : 0 < Z x := by
    obtain ⟨j, hj⟩ := full x
    apply Finset.sum_pos' (fun k _ => nn x k)
    exact ⟨j, Finset.mem_univ _, by simpa [w, hj] using pos x⟩
  have hit (x : A) (i : α) (hi : ∀ k, x.val k ≤ x.val i)
      (j : β) (hj : 0 < w x j / Z x) : R i j := by
    by_contra hn
    have hl : u j i x ≤ D j x := Finset.le_sup' (fun k => u j k x) (Finset.mem_univ i)
    rw [show u j i x = x.val i by simp [u, hn]] at hl
    obtain ⟨k, hk⟩ := att x
    exact hj.not_ge (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hk.le.trans ((hi k).trans hl))) (denom x).le)
  let q := fun (x : A) (j : β) => w x j / Z x
  have mem (x : A) : q x ∈ B := by
    apply (hB _).mpr
    refine ⟨fun j => div_nonneg (nn x j) (denom x).le, ?_, ?_⟩
    · have hs := hasSum_fintype (q x)
      have he : ∑ j, q x j = 1 := by
        unfold q
        rw [← Finset.sum_div]
        exact div_self (denom x).ne'
      rwa [he] at hs
    · obtain ⟨i, hi⟩ := att x
      exact ⟨i, hit x i (fun k => (hmax x k).trans hi.le)⟩
  have cm : Continuous M := by
    exact Continuous.finset_sup'_apply (f := fun i (x : A) => x.val i)
      Finset.univ_nonempty (fun i _ => (continuous_apply i).comp continuous_subtype_val)
  have cd (j : β) : Continuous (D j) := by
    apply Continuous.finset_sup'_apply (f := u j)
    intro i _
    by_cases h : R i j
    · simp only [u, h, if_true]
      exact continuous_const
    · simp only [u, h, if_false]
      exact (continuous_apply i).comp continuous_subtype_val
  have cw (j : β) : Continuous (fun x => w x j) := cm.sub (cd j)
  have cz : Continuous Z := continuous_finsetSum _ (fun j _ => cw j)
  have cq : Continuous q := continuous_pi fun j => (cw j).div cz (fun x => (denom x).ne')
  refine ⟨⟨fun x => ⟨q x, mem x⟩, cq.subtype_mk _⟩, ?_, hit⟩
  intro x j
  change _ ↔ ∀ k, w x k / Z x ≤ w x j / Z x
  rw [zero]
  constructor
  · intro hj k
    apply (div_le_div_iff_of_pos_right (denom x)).mpr
    exact sub_le_sub_left (hj.trans_le (low x k)) _
  · intro hj
    obtain ⟨k, hk⟩ := full x
    have hl := (div_le_div_iff_of_pos_right (denom x)).mp (hj k)
    unfold w at hl
    exact le_antisymm (by linarith) (low x j)

/-- If a composite and the identity stay in a common relation simplex
pointwise, their straight-line interpolation stays in the realization. -/
lemma straight (R : α → β → Prop)
    (hA : ∀ x, x ∈ A ↔ (∀ i, 0 ≤ x i) ∧ HasSum x 1 ∧ ∃ j, ∀ i, 0 < x i → R i j)
    (f : C(A, A)) (hf : ∀ x : A, ∃ j : β,
      (∀ i, 0 < x.val i → R i j) ∧ (∀ i, 0 < (f x).val i → R i j)) :
    f.Homotopic (ContinuousMap.id A) := by
  let H := fun p : I × A => fun i =>
    (1 - p.1.val) * (f p.2).val i + p.1.val * p.2.val i
  have mem (p : I × A) : H p ∈ A := by
    apply (hA _).mpr
    have ha := (hA _).mp (f p.2).property
    have hb := (hA _).mp p.2.property
    have ht := sub_nonneg.mpr p.1.property.2
    refine ⟨fun i => add_nonneg (mul_nonneg ht (ha.1 i))
      (mul_nonneg p.1.property.1 (hb.1 i)), ?_, ?_⟩
    · have hs := (ha.2.1.mul_left (1-p.1.val)).add (hb.2.1.mul_left p.1.val)
      rw [mul_one, mul_one, sub_add_cancel] at hs
      exact hs
    · obtain ⟨j, hx, hy⟩ := hf p.2
      refine ⟨j, fun i hi => ?_⟩
      by_contra hn
      have ha' := le_of_not_gt (fun hp => hn (hy i hp))
      have hb' := le_of_not_gt (fun hp => hn (hx i hp))
      exact hi.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht ha')
        (mul_nonpos_of_nonneg_of_nonpos p.1.property.1 hb'))
  have hcont : Continuous H := by
    have ht : Continuous (fun p : I × A => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    apply continuous_pi
    intro i
    exact ((continuous_const.sub ht).mul ((continuous_apply i).comp
      (continuous_subtype_val.comp (f.continuous.comp continuous_snd)))).add
      (ht.mul ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
  refine ⟨⟨⟨fun p => ⟨H p, mem p⟩, hcont.subtype_mk _⟩, ?_, ?_⟩⟩
  · intro x
    apply Subtype.ext
    funext i
    simp [H]
  · intro x
    apply Subtype.ext
    funext i
    simp [H]

/-- A witness for x is maximal after the first map. The second map
therefore sends the intermediate point to the same simplex as x. -/
lemma composite (R : α → β → Prop)
    (hA : ∀ x, x ∈ A ↔ (∀ i, 0 ≤ x i) ∧ HasSum x 1 ∧ ∃ j, ∀ i, 0 < x i → R i j)
    (f : C(A, B)) (g : C(B, A))
    (hf : ∀ (x : A) (j : β), (∀ i, 0 < x.val i → R i j) ↔
      ∀ k, (f x).val k ≤ (f x).val j)
    (hg : ∀ (y : B) (j : β), (∀ k, y.val k ≤ y.val j) →
      ∀ i, 0 < (g y).val i → R i j) :
    (g.comp f).Homotopic (ContinuousMap.id A) := by
  apply straight R hA
  intro x
  obtain ⟨j, hj⟩ := ((hA _).mp x.property).2.2
  exact ⟨j, hj, hg (f x) j ((hf x j).mp hj)⟩

end OMA.Dowker

theorem OMA.solution : OMA.R_arxiv_2205_09237_R1_H1_R1.H1 := by
  intro α β _ _ R A B hA hB
  obtain ⟨f, hf, hf'⟩ := OMA.Dowker.scores R hA hB
  obtain ⟨g, hg, hg'⟩ := OMA.Dowker.scores (fun j i => R i j) hB hA
  exact ⟨⟨f, g, OMA.Dowker.composite R hA f g hf hg',
    OMA.Dowker.composite (fun j i => R i j) hB g f hg hf'⟩⟩
