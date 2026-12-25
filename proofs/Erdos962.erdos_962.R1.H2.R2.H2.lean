import OMAReductions.R_Erdos962_erdos_962_R1_H2_R2
import Mathlib

/-!
# Binomial moments of the number of prime divisors in a fixed family
-/
-- Credit: @ihor-sokoliuk

open Finset

theorem OMA.solution : OMA.R_Erdos962_erdos_962_R1_H2_R2.H2 := by
  intro P hP m r k
  have multiples (q : ℕ) :
      (m + r) / q - m / q = ((Ioc m (m + r)).filter (fun x => q ∣ x)).card := by
    have sub : ((Ioc 0 m).filter (fun x => q ∣ x)) ⊆
        ((Ioc 0 (m + r)).filter (fun x => q ∣ x)) := by
      intro x hx
      simp only [mem_filter, mem_Ioc] at hx ⊢
      exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
    rw [← Nat.Ioc_filter_dvd_card_eq_div, ← Nat.Ioc_filter_dvd_card_eq_div,
        ← card_sdiff_of_subset sub]
    congr 1
    ext x
    simp only [mem_filter, mem_Ioc]
    grind
  have fiber (x : ℕ) :
      ((P.powersetCard k).filter (fun S => (∏ p ∈ S, p) ∣ x)) =
      (P.filter (fun p => p ∣ x)).powersetCard k := by
    ext S
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hsize⟩, hd⟩
      refine ⟨fun p hp => mem_filter.mpr ⟨hsub hp, ?_⟩, hsize⟩
      exact dvd_trans (dvd_prod_of_mem (fun p => p) hp) hd
    · rintro ⟨hsub, hsize⟩
      refine ⟨⟨fun p hp => (mem_filter.mp (hsub hp)).1, hsize⟩, ?_⟩
      exact prod_primes_dvd x (fun p hp =>
        (hP p (mem_filter.mp (hsub hp)).1).prime) (fun p hp => (mem_filter.mp (hsub hp)).2)
  calc
    _ = ∑ S ∈ P.powersetCard k, ∑ x ∈ Ioc m (m + r),
        if (∏ p ∈ S, p) ∣ x then (1 : ℤ) else 0 := by
          apply sum_congr rfl
          intro S _
          rw [multiples, sum_boole]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_boole, fiber, card_powersetCard]

