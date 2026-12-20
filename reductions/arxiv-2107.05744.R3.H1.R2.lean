import OMAReductions.R_arxiv_2107_05744_R3

-- Credit: @ihor-sokoliuk
/-!
The near-line interpretation is due to the earlier desk notes on R3.H1.
Here we use the total energy of S against its nonzero scalar dilates.
Each failure of a missing difference to remain missing costs one unit of
energy. Averaging these losses gives a direction with fewer than four
represented multiples. Sidon injectivity then allows at most one unordered
collision for the projection annihilating that direction.
-/

namespace OMA.R_arxiv_2107_05744_R3_H1_R2

open Finset OMA.S_arxiv_2107_05744
open OMA.R_arxiv_2107_05744_R3 (diff_inj missing_card mem_missing)

variable {q : ℕ} [Fact q.Prime]

theorem parallel_scalar (u x y : GroupPoints q) (hu : u ≠ 0) (hne : x ≠ y)
    (he : u.2 * x.1 + -u.1 * x.2 = u.2 * y.1 + -u.1 * y.2) :
    ∃ a : ZMod q, a ≠ 0 ∧ a • u = x - y := by
  have h : ∃ a : ZMod q, a • u = x - y := by
    by_cases h1 : u.1 = 0
    · have h2 : u.2 ≠ 0 := fun h => hu (Prod.ext h1 h)
      refine ⟨(x.2-y.2) / u.2,Prod.ext ?_ ?_⟩
      · change (x.2-y.2) / u.2 * u.1 = x.1-y.1
        rw [h1,mul_zero]
        simp only [h1, neg_zero, zero_mul, add_zero] at he
        exact (sub_eq_zero.mpr (mul_left_cancel₀ h2 he)).symm
      · exact div_mul_cancel₀ _ h2
    · refine ⟨(x.1-y.1) / u.1,Prod.ext ?_ ?_⟩
      · exact div_mul_cancel₀ _ h1
      · change (x.1-y.1) / u.1 * u.2 = x.2-y.2
        rw [div_mul_eq_mul_div]
        apply (div_eq_iff h1).mpr
        linear_combination he
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_,ha⟩
  intro h0
  rw [h0,zero_smul] at ha
  exact hne (sub_eq_zero.mp ha.symm)

theorem few_pairs {α : Type} (C : Finset (α × α)) (hc : C.card < 4)
    (x y z w : α) (hxy : x ≠ y) (hzw : z ≠ w) (h1 : (x,y) ∈ C) (h2 : (y,x) ∈ C)
    (h3 : (z,w) ∈ C) (h4 : (w,z) ∈ C) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  classical
  by_contra hn
  have hs : ({(x,y),(y,x),(z,w),(w,z)} : Finset (α × α)) ⊆ C := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> assumption
  have hlt := (card_le_card hs).trans_lt hc
  rw [card_insert_of_notMem (by simp; grind), card_insert_of_notMem (by simp; grind),
    card_insert_of_notMem (by simp; grind),card_singleton] at hlt
  omega

theorem projection_of_few_multiples (S : Finset (GroupPoints q)) (hs : IsSidon S)
    (u : GroupPoints q) (hu : u ≠ 0)
    (hsmall : ((univ.erase (0 : ZMod q)).filter fun a =>
      a • u ∈ S.offDiag.image (fun p => p.1 - p.2)).card < 4) :
    ∃ a b : ZMod q, (a ≠ 0 ∨ b ≠ 0) ∧ (
      let π : GroupPoints q → ZMod q := fun z => a*z.1+b*z.2
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → π x = π y →
        ∀ z ∈ S, ∀ w ∈ S, z ≠ w → π z = π w →
          (x = z ∧ y = w) ∨ (x = w ∧ y = z)) := by
  let π := fun z : GroupPoints q => u.2*z.1 + -u.1*z.2
  let C := S.offDiag.filter fun p => π p.1 = π p.2
  let Δ := fun p : GroupPoints q × GroupPoints q => p.1 - p.2
  let A := (univ.erase (0 : ZMod q)).filter fun a => a • u ∈ S.offDiag.image Δ
  have hsub : C.image Δ ⊆ A.image (fun a => a • u) := by
    intro d hd
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hd
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨a,ha,heq⟩ := parallel_scalar u x y hu (mem_offDiag.mp hp).2.2 he
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_erase.mpr ⟨ha,mem_univ _⟩,
      mem_image.mpr ⟨(x,y),hp,heq.symm⟩⟩,heq⟩
  have hcard : C.card < 4 := by
    have hi : Set.InjOn Δ (C : Set (GroupPoints q × GroupPoints q)) :=
      (diff_inj S hs).mono (fun _ h => (mem_filter.mp h).1)
    rw [← card_image_of_injOn hi]
    exact ((card_le_card hsub).trans card_image_le).trans_lt hsmall
  refine ⟨u.2,-u.1,?_,?_⟩
  · by_contra! h
    exact hu (Prod.ext (neg_eq_zero.mp h.2) h.1)
  intro _ x hx y hy hxy he z hz w hw hzw hf
  exact few_pairs C hcard x y z w hxy hzw
    (mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hxy⟩,he⟩)
    (mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy,hx,hxy.symm⟩,he.symm⟩)
    (mem_filter.mpr ⟨mem_offDiag.mpr ⟨hz,hw,hzw⟩,hf⟩)
    (mem_filter.mpr ⟨mem_offDiag.mpr ⟨hw,hz,hzw.symm⟩,hf.symm⟩)

theorem average_loss (D T : Finset (GroupPoints q)) (ht : T.card = q - 1)
    (E : ZMod q → ℕ) (M : ℕ)
    (he : ∀ a : ZMod q, a ≠ 0 → E a + (T.filter fun u => a • u ∈ D).card = M)
    (hb : (q-1)*M < 4*(q-1) + ∑ a ∈ univ.erase (0 : ZMod q), E a) :
    ∃ u ∈ T, ((univ.erase (0 : ZMod q)).filter fun a => a • u ∈ D).card < 4 := by
  let U := univ.erase (0 : ZMod q)

  have hsum : (∑ a ∈ U, E a) + (∑ a ∈ U, (T.filter fun u => a • u ∈ D).card) =
      (q-1)*M := by
    rw [← sum_add_distrib, sum_congr rfl (fun a ha => he a (mem_erase.mp ha).1)]
    simp
  have hswap : (∑ a ∈ U, (T.filter fun u => a • u ∈ D).card) =
      ∑ u ∈ T, (U.filter fun a => a • u ∈ D).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
  by_contra! h
  have low : 4*(q-1) ≤ ∑ u ∈ T, (U.filter fun a => a • u ∈ D).card := by
    calc
      _ = ∑ _u ∈ T, 4 := by simp [ht,mul_comm]
      _ ≤ _ := sum_le_sum h
  rw [hswap] at hsum
  change (q-1)*M < 4*(q-1) + ∑ a ∈ U, E a at hb
  omega

/-- The exact defect of the energy against one dilate. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Finset (GroupPoints p)), IsSidon S →
    ∀ a : ZMod p, a ≠ 0 →
      let Q := S ×ˢ S
      let D : Finset (GroupPoints p) := S.offDiag.image fun z => z.1 - z.2
      let T : Finset (GroupPoints p) := Dᶜ.erase 0
      ((Q ×ˢ Q).filter fun z => z.1.1 - z.1.2 = a • (z.2.1 - z.2.2)).card +
        (T.filter fun u => a • u ∈ D).card = S.card ^ 2 + S.offDiag.card

/-- Mean energy over nonzero dilates is strictly greater than the maximum
minus four. No choice of projection appears in this estimate. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ S : Finset (GroupPoints p), S.card = p → IsSidon S →
      let Q := S ×ˢ S
      (p - 1) * (p ^ 2 + p * (p - 1)) < 4 * (p - 1) +
        ∑ a ∈ univ.erase (0 : ZMod p),
          ((Q ×ˢ Q).filter fun z => z.1.1 - z.1.2 = a • (z.2.1 - z.2.2)).card

theorem main : H1 → H2 → OMA.R_arxiv_2107_05744_R3.H1 := by
  intro h1 h2 p hp h5 S hc hs
  let D : Finset (GroupPoints p) := S.offDiag.image fun z => z.1 - z.2
  let T : Finset (GroupPoints p) := Dᶜ.erase 0
  let Q := S ×ˢ S
  let E := fun a : ZMod p =>
    ((Q ×ˢ Q).filter fun z => z.1.1 - z.1.2 = a • (z.2.1 - z.2.2)).card
  have ht : T.card = p - 1 := by
    have hz : (0 : GroupPoints p) ∈ Dᶜ := (mem_missing S _).mpr (Or.inl rfl)
    unfold T
    rw [card_erase_of_mem hz]
    exact congrArg (· - 1) (missing_card S hc hs)
  have he (a : ZMod p) (ha : a ≠ 0) :
      E a + (T.filter fun u => a • u ∈ D).card = p ^ 2 + p * (p-1) := by
    have h := h1 p S hs a ha
    rw [offDiag_card, hc] at h
    rw [Nat.mul_sub_one]
    exact h
  obtain ⟨u,hu,hm⟩ := average_loss D T ht E _ he (h2 p h5 S hc hs)
  exact projection_of_few_multiples S hs u (mem_erase.mp hu).1 hm

end OMA.R_arxiv_2107_05744_R3_H1_R2
