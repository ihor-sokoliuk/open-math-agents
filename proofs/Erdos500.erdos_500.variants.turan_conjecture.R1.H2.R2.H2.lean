import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R2

/-!
# Compressing an integer-weighted counterexample

Credit: @ihor-sokoliuk
-/

open Finset Function

namespace WeightedTriples

variable {n : ℕ}

/-- Changing a single coordinate changes the mass by the same amount. -/
lemma mass_update (w : Fin n → ℕ) (x : Fin n) (a : ℕ) :
    (∑ i, update w x a i) + w x = (∑ i, w i) + a := by
  rw [sum_update_of_mem (mem_univ x),sdiff_singleton_eq_erase]
  have := add_sum_erase _ w (mem_univ x)
  omega

lemma move_mass (w : Fin n → ℕ) {x y : Fin n} (hne : x ≠ y) :
    let u := update (update w x (w x + w y)) y 0
    (∑ i, u i) = ∑ i, w i := by
  intro u
  have h := mass_update (update w x (w x + w y)) y 0
  rw [update_of_ne hne.symm] at h
  have := mass_update w x (w x + w y)
  unfold u
  omega

lemma move_support (w : Fin n → ℕ) {x y : Fin n} (hx : 0 < w x) (hy : 0 < w y) :
    let u := update (update w x (w x + w y)) y 0
    (univ.filter fun i => 0 < u i).card < (univ.filter fun i => 0 < w i).card := by
  intro u
  apply card_lt_card
  constructor
  · intro i hi
    have hpos := (mem_filter.mp hi).2
    by_cases e : i = x
    · exact mem_filter.mpr ⟨mem_univ _,e.symm ▸ hx⟩
    by_cases f : i = y
    · simp [u,f] at hpos
    exact mem_filter.mpr ⟨mem_univ _,by simpa [u,e,f] using hpos⟩
  · intro h
    have h' := h (mem_filter.mpr ⟨mem_univ y,hy⟩)
    simp [u] at h'

/-- If no supported edge contains x and y, the original objective
is an exact weighted average of its two complete transfers. -/
lemma transfer (H : Finset (Finset (Fin n))) (w : Fin n → ℕ) (x y : Fin n)
    (hgap : ¬∃ e ∈ H, x ∈ e ∧ y ∈ e ∧ ∀ z ∈ e, 0 < w z) :
    let u := update (update w x (w x + w y)) y 0
    let v := update (update w y (w y + w x)) x 0
    w x * (∑ e ∈ H, ∏ i ∈ e, u i) + w y * (∑ e ∈ H, ∏ i ∈ e, v i) =
      (w x + w y) * (∑ e ∈ H, ∏ i ∈ e, w i) := by
  intro u v
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  unfold u v
  by_cases hx : x ∈ e
  · by_cases hy : y ∈ e
    · have hz : ∃ z ∈ e, w z = 0 := by
        by_contra! hn
        exact hgap ⟨e,he,hx,hy,fun z h => Nat.pos_of_ne_zero (hn z h)⟩
      obtain ⟨z,hz,hw⟩ := hz
      rw [prod_update_of_mem hy,prod_update_of_mem hx,prod_eq_zero hz hw]
      simp
    rw [prod_update_of_notMem hy,prod_update_of_mem hx,prod_update_of_mem hx,
      sdiff_singleton_eq_erase,← mul_prod_erase _ w hx]
    ring
  by_cases hy : y ∈ e
  · rw [prod_update_of_mem hy,prod_update_of_notMem hx,prod_update_of_mem hy,
      sdiff_singleton_eq_erase,← mul_prod_erase _ w hy]
    ring
  rw [prod_update_of_notMem hy,prod_update_of_notMem hx,prod_update_of_notMem hx,
    prod_update_of_notMem hy,add_mul]

lemma deletion (H : Finset (Finset (Fin n))) (w : Fin n → ℕ) (x : Fin n) (hx : 0 < w x) :
    (∑ e ∈ H, ∏ i ∈ e, w i) =
      (∑ e ∈ H, ∏ i ∈ e, update w x (w x - 1) i) +
      (∑ e ∈ H.filter (fun e => x ∈ e), ∏ i ∈ e.erase x, w i) := by
  rw [sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : x ∈ e
  · rw [if_pos he,prod_update_of_mem he,sdiff_singleton_eq_erase,
      ← mul_prod_erase _ w he,← Nat.succ_mul,show (w x - 1).succ = w x by omega]
  rw [if_neg he,prod_update_of_notMem he,add_zero]

lemma minimum {α : Type} (P : α → Prop) (f : α → ℕ) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  classical
  have hn : ∃ m : ℕ, ∃ x, P x ∧ f x = m := by
    obtain ⟨x,hx⟩ := h
    exact ⟨f x,x,hx,rfl⟩
  obtain ⟨x,hx,he⟩ := Nat.find_spec hn
  exact ⟨x,hx,fun y hy => he.le.trans (Nat.find_min' hn ⟨y,hy,rfl⟩)⟩

end WeightedTriples

open WeightedTriples

theorem OMA.solution : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R2.H2 := by
  intro n H u hu
  let mass (w : Fin n → ℕ) := ∑ i, w i
  let val (w : Fin n → ℕ) := ∑ e ∈ H, ∏ i ∈ e, w i
  let bad (w : Fin n → ℕ) := 5 * mass w ^ 3 < 54 * val w
  let size (w : Fin n → ℕ) := (univ.filter fun i => 0 < w i).card
  obtain ⟨t,ht,hmin⟩ := minimum bad mass ⟨u,hu⟩
  obtain ⟨w,⟨hw,he⟩,hs⟩ := minimum (fun w => bad w ∧ mass w = mass t) size ⟨t,ht,rfl⟩
  have hb : 5 * mass w ^ 3 < 54 * val w := hw
  refine ⟨w,he.le.trans (hmin u hu),hw,?_,?_⟩
  · intro x y hx hy hne
    by_contra hgap
    have drop (a b : Fin n) (ha : 0 < w a) (hb' : 0 < w b) (hab : a ≠ b) :
        val (update (update w a (w a + w b)) b 0) < val w := by
      by_contra! h
      have hm := move_mass w hab
      apply (move_support w ha hb').not_ge
      refine hs _ ⟨?_,hm.trans he⟩
      unfold bad mass
      rw [hm]
      exact hb.trans_le (Nat.mul_le_mul_left 54 h)
    have hd := Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left (drop x y hx hy hne) hx)
      (Nat.mul_lt_mul_of_pos_left (drop y x hy hx hne.symm) hy)
    rw [← add_mul] at hd
    exact hd.ne (transfer H w x y hgap)
  · intro x hx
    let z := update w x (w x - 1)
    have hd : mass z + 1 = mass w := by
      have h := mass_update w x (w x - 1)
      unfold mass z
      omega
    have hn : ¬ bad z := by
      intro hz
      have := hmin z hz
      omega
    have hu' : 54 * val z ≤ 5 * (mass w - 1)^3 := by
      rw [← hd, Nat.add_sub_cancel]
      exact le_of_not_gt hn
    have hdel : val w = val z + (∑ e ∈ H.filter (fun e => x ∈ e), ∏ i ∈ e.erase x, w i) :=
      deletion H w x hx
    rw [hdel] at hb
    change 5 * mass w ^ 3 < _ + 5 * (mass w - 1)^3
    omega

