import OMAReductions.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R2

/-!
# Exact evaluation of the additive energy by matched signed differences

Credit: @ihor-sokoliuk
-/

open Finset
open scoped Classical

namespace SignedDigits

/-- The two coordinates of each pair can coincide in exactly two ways. -/
lemma fiber_size (k : ℕ) (w : Fin k → Fin 3) :
    (univ.filter (fun p : Fin k → Fin 2 × Fin 2 =>
      ∀ i, (p i).1.val + 1 = (w i).val + (p i).2.val)).card =
      2 ^ (univ.filter fun i => w i = 1).card := by
  let S := fun d : Fin 3 => univ.filter (fun z : Fin 2 × Fin 2 => z.1.val + 1 = d.val + z.2.val)
  have hc (d : Fin 3) : (S d).card = if d = 1 then 2 else 1 := by
    fin_cases d <;> decide
  have he : (univ.filter (fun p : Fin k → Fin 2 × Fin 2 =>
      ∀ i, (p i).1.val + 1 = (w i).val + (p i).2.val)) =
      Fintype.piFinset (fun i => S (w i)) := by
    ext p
    simp [Fintype.mem_piFinset, S]
  rw [he, Fintype.card_piFinset]
  simp only [hc]
  rw [← prod_filter, prod_const]

/-- Offsetting each signed digit by one preserves the numerical difference
after subtracting the all-middle word. -/
lemma offset (b k : ℕ) (p : Fin k → Fin 2 × Fin 2) (w : Fin k → Fin 3)
    (hp : ∀ i, (p i).1.val + 1 = (w i).val + (p i).2.val) :
    Nat.ofDigits b (List.ofFn fun i => (p i).1.val) + Nat.ofDigits b (List.ofFn fun _ : Fin k => 1) =
    Nat.ofDigits b (List.ofFn fun i => (w i).val) + Nat.ofDigits b (List.ofFn fun i => (p i).2.val) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := ih (fun i => p i.succ) (fun i => w i.succ) (fun i => hp i.succ)
    simp only [List.ofFn_succ, Nat.ofDigits_cons]
    rw [add_add_add_comm, add_add_add_comm (w 0).val, ← mul_add, ← mul_add, hp, ht]

lemma displacement_sum (b k : ℕ) (hb : 3 ≤ b) (F : ℤ → ℕ) :
    let S := univ.image (fun x : Fin k → Fin 2 => Nat.ofDigits b (List.ofFn fun i => (x i).val))
    (∑ z ∈ S ×ˢ S, F ((z.1 : ℤ) - z.2)) =
      ∑ w : Fin k → Fin 3, 2 ^ (univ.filter fun i => w i = 1).card *
        F (((Nat.ofDigits b (List.ofFn fun i => (w i).val) : ℕ) : ℤ) -
          ((Nat.ofDigits b (List.ofFn fun _ : Fin k => 1) : ℕ) : ℤ)) := by
  let g := fun x : Fin k → Fin 2 => Nat.ofDigits b (List.ofFn fun i => (x i).val)
  let P := fun p : Fin k → Fin 2 × Fin 2 =>
    (g (fun i => (p i).1), g (fun i => (p i).2))
  let W := fun (p : Fin k → Fin 2 × Fin 2) (i : Fin k) =>
    (⟨(p i).1.val + 1 - (p i).2.val, by omega⟩ : Fin 3)
  have hw (p : Fin k → Fin 2 × Fin 2) (i : Fin k) :
      (p i).1.val + 1 = (W p i).val + (p i).2.val := by dsimp [W]; omega
  have hg : Function.Injective g :=
    OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R2.word_injective (by omega) (by omega)
  have hi : Function.Injective P := by
    intro p q he
    have h₁ : (fun i => (p i).1) = (fun i => (q i).1) := hg (congrArg Prod.fst he)
    have h₂ : (fun i => (p i).2) = (fun i => (q i).2) := hg (congrArg Prod.snd he)
    exact funext (fun i => Prod.ext (congrFun h₁ i) (congrFun h₂ i))
  have he : (univ.image g) ×ˢ (univ.image g) = univ.image P := by
    ext z
    constructor
    · intro hz
      obtain ⟨hx, hy⟩ := mem_product.mp hz
      obtain ⟨x, _, hx⟩ := mem_image.mp hx
      obtain ⟨y, _, hy⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨fun i => (x i, y i), mem_univ _, Prod.ext hx hy⟩
    · intro hz
      obtain ⟨p, _, rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_image_of_mem g (mem_univ _), mem_image_of_mem g (mem_univ _)⟩
  dsimp only
  rw [he, sum_image hi.injOn, ← sum_fiberwise univ W]
  refine sum_congr rfl (fun w _ => ?_)
  have hf : univ.filter (fun p => W p = w) = univ.filter
      (fun p : Fin k → Fin 2 × Fin 2 => ∀ i, (p i).1.val + 1 = (w i).val + (p i).2.val) := by
    refine filter_congr (fun p _ => ⟨fun h => h ▸ hw p, fun h => ?_⟩)
    funext i
    apply Fin.ext
    have := h i
    have := hw p i
    omega
  rw [hf, ← fiber_size, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro p hp
  apply congrArg F
  have ho := offset b k p w (mem_filter.mp hp).2
  dsimp only [P, g]
  omega

lemma energy (k l : ℕ) :
  let value := fun (b k : ℕ) (w : Fin k → Fin 3) =>
    ((Nat.ofDigits b (List.ofFn fun i => (w i).val) : ℕ) : ℤ) -
      ((Nat.ofDigits b (List.ofFn fun _ : Fin k => 1) : ℕ) : ℤ)
  let weight := fun (k : ℕ) (w : Fin k → Fin 3) =>
    (2 : ℕ) ^ (univ.filter fun i => w i = 1).card
  let block := fun b k : ℕ =>
    univ.image (fun x : Fin k → Fin 2 => Nat.ofDigits b (List.ofFn fun i => (x i).val))
  addEnergy (block 3 k) (block 4 l) =
    ∑ u : Fin k → Fin 3, ∑ v : Fin l → Fin 3,
      if value 3 k u + value 4 l v = 0 then weight k u * weight l v else 0 := by
  let value := fun (b k : ℕ) (w : Fin k → Fin 3) =>
    ((Nat.ofDigits b (List.ofFn fun i => (w i).val) : ℕ) : ℤ) -
      ((Nat.ofDigits b (List.ofFn fun _ : Fin k => 1) : ℕ) : ℤ)
  let weight := fun (k : ℕ) (w : Fin k → Fin 3) =>
    (2 : ℕ) ^ (univ.filter fun i => w i = 1).card
  let block := fun b k : ℕ =>
    univ.image (fun x : Fin k → Fin 2 => Nat.ofDigits b (List.ofFn fun i => (x i).val))
  let T := block 3 k
  let Q := block 4 l
  let F := fun d : ℤ => ∑ z ∈ Q ×ˢ Q, if d + ((z.1 : ℤ) - z.2) = 0 then (1 : ℕ) else 0
  calc
    addEnergy T Q = ∑ z ∈ T ×ˢ T, F ((z.1 : ℤ) - z.2) := by
      rw [addEnergy, card_eq_sum_ones, sum_filter, sum_product]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      dsimp only
      split_ifs <;> omega
    _ = ∑ u : Fin k → Fin 3, weight k u * F (value 3 k u) :=
      displacement_sum 3 k (by decide) F
    _ = _ := by
      refine sum_congr rfl (fun u _ => ?_)
      have hq : F (value 3 k u) = ∑ v : Fin l → Fin 3, weight l v *
          (if value 3 k u + value 4 l v = 0 then 1 else 0) :=
        displacement_sum 4 l (by decide) (fun d => if value 3 k u + d = 0 then 1 else 0)
      rw [hq, mul_sum]
      refine sum_congr rfl (fun v _ => ?_)
      split_ifs <;> simp [weight]

end SignedDigits

theorem OMA.solution : OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R2.H2 := by
  unfold OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R2.H2
  dsimp only
  intro k l
  refine ⟨?energy, ?mass⟩
  case mass =>
    have hcard := (OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R2.block_data 4 l (by decide)).1
    have hm := SignedDigits.displacement_sum 4 l (by decide) (fun _ => 1)
    simpa only [sum_const, nsmul_eq_mul, mul_one, card_product, hcard, sq, Nat.cast_id] using hm.symm
  let value := fun (b k : ℕ) (w : Fin k → Fin 3) =>
    ((Nat.ofDigits b (List.ofFn fun i => (w i).val) : ℕ) : ℤ) -
      ((Nat.ofDigits b (List.ofFn fun _ : Fin k => 1) : ℕ) : ℤ)
  let weight := fun (k : ℕ) (w : Fin k → Fin 3) =>
    (2 : ℕ) ^ (univ.filter fun i => w i = 1).card
  let f := fun u : Fin k → Fin 3 => ∑ v : Fin l → Fin 3,
    if value 3 k u + value 4 l v = 0 then weight k u * weight l v else 0
  let z := fun _ : Fin k => (1 : Fin 3)
  let t := fun _ : Fin l => (1 : Fin 3)
  have hz : value 3 k z = 0 := sub_self _
  have ht : value 4 l t = 0 := sub_self _
  have hzero : f z = 2 ^ k * 2 ^ l := by
    unfold f
    rw [sum_eq_single t]
    · rw [hz, ht, if_pos (by simp)]
      simp [z, t, weight]
    · intro v _ hne
      rw [hz, zero_add]
      exact if_neg (fun h => hne (OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R2.value_injective 4 l (by decide) (h.trans ht.symm)))
    · simp
  exact (SignedDigits.energy k l).trans
    ((add_sum_erase univ f (mem_univ z)).symm.trans (congrArg (· + _) hzero))

