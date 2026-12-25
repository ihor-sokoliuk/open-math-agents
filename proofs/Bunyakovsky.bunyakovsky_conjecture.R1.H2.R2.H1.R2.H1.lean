import OMAReductions.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H1_R2

/-!
# Exact root counts of primitive quadratics

At an odd prime not dividing the leading coefficient, the affine change
x ↦ 2ax+b bijects the roots with the square roots of the discriminant.
The other cases are linear or are computed directly in characteristic two.
-/

-- Credit: @ihor-sokoliuk

open Polynomial Finset OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H1_R2

private lemma square_count {p : ℕ} [Fact p.Prime] (h₂ : (2 : ZMod p) ≠ 0)
    (D : ZMod p) :
    (univ.filter fun y : ZMod p => y ^ 2 = D).card =
      if D = 0 then 1 else if ∃ t : ZMod p, t ^ 2 = D then 2 else 0 := by
  by_cases hd : D = 0
  · subst D
    have hz : (univ.filter fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y
      simp
    rw [hz, card_singleton, if_pos rfl]
  rw [if_neg hd]
  by_cases h : ∃ t : ZMod p, t ^ 2 = D
  · rw [if_pos h]
    obtain ⟨t, ht⟩ := h
    have hn : t ≠ -t := by
      intro he
      have hz : (2 : ZMod p) * t = 0 := by
        rw [two_mul]
        exact eq_neg_iff_add_eq_zero.mp he
      have ht₀ := (mul_eq_zero.mp hz).resolve_left h₂
      exact hd (by rw [← ht, ht₀]; simp)
    have eq : (univ.filter fun y : ZMod p => y ^ 2 = D) = {t, -t} := by
      ext y
      simp [← ht, sq_eq_sq_iff_eq_or_eq_neg]
    rw [eq]
    simp [hn]
  · rw [if_neg h]
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_of_forall_notMem fun y hy => h ⟨y, (mem_filter.mp hy).2⟩

private lemma two_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma field_count {p : ℕ} [Fact p.Prime] (a b c : ZMod p)
    (ht : p = 2 → c ≠ 0) (hn : a = 0 → b = 0 → c ≠ 0) :
    (univ.filter fun x : ZMod p => a * x ^ 2 + b * x + c = 0).card =
      (if p = 2 then (if a + b + c = 0 then 1 else 0)
       else if a = 0 then (if b = 0 then 0 else 1)
       else if b ^ 2 - 4 * a * c = 0 then 1
       else if ∃ t : ZMod p, t ^ 2 = b ^ 2 - 4 * a * c then 2 else 0) := by
  by_cases h : p = 2
  · subst p
    have hc := ht rfl
    have hu : (univ.filter fun x : ZMod 2 => a * x ^ 2 + b * x + c = 0) =
        if a + b + c = 0 then {1} else ∅ := by
      ext x
      rcases two_cases x with rfl | rfl <;> split <;> simp_all
    rw [hu, if_pos rfl]
    split <;> simp
  rw [if_neg h]
  by_cases ha : a = 0
  · rw [if_pos ha]
    by_cases hb : b = 0
    · simp [ha, hb, hn ha hb]
    rw [if_neg hb]
    have eq : (univ.filter fun x : ZMod p => a * x ^ 2 + b * x + c = 0) = {-c / b} := by
      ext x
      simp [ha, eq_div_iff hb, mul_comm b x, eq_neg_iff_add_eq_zero]
    rw [eq, card_singleton]
  rw [if_neg ha]
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using hz)
    exact h (le_antisymm (Nat.le_of_dvd (by decide) hd) (Fact.out : p.Prime).two_le)
  have hₐ := mul_ne_zero h₂ ha
  have h₄ : (4 : ZMod p) * a ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact mul_ne_zero (mul_ne_zero h₂ h₂) ha
  have iffSq (x : ZMod p) :
      a * x ^ 2 + b * x + c = 0 ↔ (2 * a * x + b) ^ 2 = b ^ 2 - 4 * a * c := by
    rw [← sub_eq_zero (a := (2 * a * x + b) ^ 2),
      show (2 * a * x + b) ^ 2 - (b ^ 2 - 4 * a * c) =
        4 * a * (a * x ^ 2 + b * x + c) by ring]
    simp [h₄]
  rw [← square_count h₂ (b ^ 2 - 4 * a * c)]
  refine Finset.card_bij (fun x _ => 2 * a * x + b) ?_ ?_ ?_
  · exact fun x hx => mem_filter.mpr ⟨mem_univ _, (iffSq x).mp (mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ he => mul_left_cancel₀ hₐ (add_right_cancel he)
  · intro y hy
    let x := (y - b) / (2 * a)
    have he : 2 * a * x + b = y := by
      unfold x
      rw [mul_div_cancel₀ _ hₐ, sub_add_cancel]
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, (iffSq x).mpr
      (by rw [he]; exact (mem_filter.mp hy).2)⟩, he⟩

theorem OMA.solution : OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H1_R2.H1 := by
  intro g hd hi ho p hp
  let a : ZMod p := g.coeff 2
  let b : ZMod p := g.coeff 1
  let c : ZMod p := g.coeff 0
  have test (k : ℕ) : (p : ℤ) ∣ g.eval (k : ℤ) ↔ a * k ^ 2 + b * k + c = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, quadratic_eval g hd]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, a, b, c]
  have ht (h : p = 2) : c ≠ 0 := by
    intro hc
    have hdv := (ZMod.intCast_zmod_eq_zero_iff_dvd (g.coeff 0) p).mp hc
    exact ho (by simpa [h] using hdv)
  have hn (ha : a = 0) (hb : b = 0) (hc : c = 0) : False := by
    have hs := OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2.admissible_of_constant g (by omega) hi
      (fun q hq hqd => by
        have := hq.two_le
        have hq2 : q = 2 := by omega
        simpa [hq2] using ho)
    obtain ⟨k, hk⟩ := hs p hp.out
    exact hk g (mem_singleton_self g) ((test k).mpr (by simp [ha, hb, hc]))
  refine Eq.trans ?_ (field_count a b c ht hn)
  refine Finset.card_bij (fun k _ => (k : ZMod p)) ?_ ?_ ?_
  · exact fun k hk => mem_filter.mpr ⟨mem_univ _, (test k).mp (mem_filter.mp hk).2⟩
  · intro k hk l hl he
    have he' := congrArg ZMod.val he
    rwa [ZMod.val_cast_of_lt (mem_range.mp (mem_filter.mp hk).1),
      ZMod.val_cast_of_lt (mem_range.mp (mem_filter.mp hl).1)] at he'
  · intro y hy
    exact ⟨y.val, mem_filter.mpr ⟨mem_range.mpr y.val_lt,
      (test _).mpr (by rw [ZMod.natCast_zmod_val]; exact (mem_filter.mp hy).2)⟩,
      ZMod.natCast_zmod_val y⟩
