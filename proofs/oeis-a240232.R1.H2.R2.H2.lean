import OMAReductions.R_oeis_a240232_R1_H2_R2
-- Credit: @ihor-sokoliuk

namespace A240232Errors
open Finset
open scoped Classical

theorem shift_of_quadratic_square {p a q : ℕ} (hp : p.Prime) (ha : 0 < a)
    (he : p + a^2 = q^2) : a = (p-1)/2 := by
  have haq : a < q := by
    by_contra! h
    have sq := Nat.pow_le_pow_left h 2
    have := hp.pos
    omega
  have prod : (q-a)*(q+a) = p := by
    zify [haq.le] at he ⊢
    nlinarith
  have dl : q-a ∣ p := ⟨q+a,prod.symm⟩
  have dr : q+a ∣ p := ⟨q-a,by rw [← prod, Nat.mul_comm]⟩
  have le := Nat.le_of_dvd hp.pos dr
  have one := (hp.eq_one_or_self_of_dvd _ dl).resolve_right (by omega)
  rw [one,one_mul] at prod
  omega

theorem proper_power_exponent {s : ℕ} (hs : IsPrimePow s) (hn : ¬ s.Prime) :
    ∃ q e : ℕ, q.Prime ∧ 2 ≤ e ∧ q^e = s := by
  obtain ⟨q,e,hq,he,h⟩ := (isPrimePow_nat_iff s).mp hs
  refine ⟨q,e,hq,?_,h⟩
  by_contra! he'
  have : e = 1 := by omega
  subst e
  exact hn (by simpa [← h] using hq)

end A240232Errors

open Finset A240232Errors
open scoped Classical

theorem OMA.solution : OMA.R_oeis_a240232_R1_H2_R2.H2 := by
  intro p N A B E hp hA hB hE
  let lin := ((range A) ×ˢ (range E)).image (fun z : ℕ × ℕ => z.1^z.2-p)
  let quad := ((range B) ×ˢ (range E)).image (fun z : ℕ × ℕ => Nat.sqrt (z.1^z.2-p))
  let bad := (Icc 1 N).filter fun a => IsPrimePow (p+a) ∧ IsPrimePow (p+a^2) ∧
      (¬ (p+a).Prime ∨ ¬ (p+a^2).Prime)
  change bad.card ≤ _
  have eBound {q e : ℕ} (hq : q.Prime) (hs : q^e ≤ p+N^2) : e < E := by
    have low := Nat.pow_le_pow_left hq.two_le e
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (low.trans_lt (hs.trans_lt hE))
  have sub : bad ⊆ (lin ∪ quad) ∪ {(p-1)/2} := by
    intro a hm
    obtain ⟨hI,h1,h2,hor⟩ := mem_filter.mp hm
    obtain ⟨ha,han⟩ := mem_Icc.mp hI
    have han2 := Nat.pow_le_pow_left han 2
    rcases hor with hnp | hnp
    · obtain ⟨q,e,hq,he,hv⟩ := proper_power_exponent h1 hnp
      have low := Nat.pow_le_pow_right hq.pos he
      have hqa : q < A := by
        by_contra! h
        have := Nat.pow_le_pow_left h 2
        omega
      have heE : e < E := eBound hq (by nlinarith [Nat.le_mul_self N])
      apply mem_union_left _ (mem_union_left _ ?_)
      exact mem_image.mpr ⟨(q,e),mem_product.mpr ⟨mem_range.mpr hqa,mem_range.mpr heE⟩,
        by change q^e-p=a; omega⟩
    · obtain ⟨q,e,hq,he,hv⟩ := proper_power_exponent h2 hnp
      by_cases square : e = 2
      · subst e
        exact mem_union_right _ (mem_singleton.mpr (shift_of_quadratic_square hp ha hv.symm))
      have low := Nat.pow_le_pow_right hq.pos (show 3 ≤ e by omega)
      have hqb : q < B := by
        by_contra! h
        have := Nat.pow_le_pow_left h 3
        omega
      have heE : e < E := eBound hq (by omega)
      apply mem_union_left _ (mem_union_right _ ?_)
      exact mem_image.mpr ⟨(q,e),mem_product.mpr ⟨mem_range.mpr hqb,mem_range.mpr heE⟩,
        by change Nat.sqrt (q^e-p)=a; rw [hv,Nat.add_sub_cancel_left,pow_two,Nat.sqrt_eq]⟩
  have hl : lin.card ≤ A*E := by simpa [lin] using
    (Finset.card_image_le (s := (range A) ×ˢ (range E)) (f := fun z : ℕ × ℕ => z.1^z.2-p))
  have hq : quad.card ≤ B*E := by simpa [quad] using
    (Finset.card_image_le (s := (range B) ×ˢ (range E)) (f := fun z : ℕ × ℕ => Nat.sqrt (z.1^z.2-p)))
  calc
    _ ≤ ((lin ∪ quad) ∪ {(p-1)/2}).card := card_le_card sub
    _ ≤ (lin ∪ quad).card + ({(p-1)/2} : Finset ℕ).card := card_union_le _ _
    _ ≤ (lin.card+quad.card)+1 := by simpa using card_union_le lin quad
    _ ≤ (A+B)*E+1 := by rw [Nat.add_mul]; omega
