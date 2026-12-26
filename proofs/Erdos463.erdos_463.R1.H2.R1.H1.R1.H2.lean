import OMAReductions.R_Erdos463_erdos_463_R1_H2_R1_H1_R1
import Mathlib

/-!
# Grouping integers by their least prime factor
-/
-- Credit: @ihor-sokoliuk

open Finset

theorem OMA.solution : OMA.R_Erdos463_erdos_463_R1_H2_R1_H1_R1.H2 := by
  intro x L z hx
  let I := Ioc x (x + L)
  let P := (Ioc 0 z).filter Nat.Prime
  have cofactor (p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
      (n * p).minFac = p ↔ n = 1 ∨ p ≤ n.minFac := by
    have big : 1 < n * p := hp.one_lt.trans_le (Nat.le_mul_of_pos_left _ hn)
    constructor
    · intro h
      apply Nat.le_minFac.mpr
      intro q hq hqn
      rw [← h]
      exact Nat.minFac_le_of_dvd hq.two_le (dvd_mul_of_dvd_left hqn p)
    · intro h
      have lower : n * p = 1 ∨ p ≤ (n * p).minFac := by
        apply Nat.le_minFac.mpr
        intro q hq hd
        rcases hq.dvd_mul.mp hd with hqn | hqp
        · exact Nat.le_minFac.mp h q hq hqn
        · exact (hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one |>.ge
      exact le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_left _ _))
        (lower.resolve_left big.ne')
  have fiber (p : ℕ) (hp : p ∈ P) :
      ((Ioc (x / p) ((x + L) / p)).filter (fun n => n = 1 ∨ p ≤ n.minFac)).card =
      (I.filter fun m => m.minFac = p).card := by
    have prime := (mem_filter.mp hp).2
    let T := (Ioc (x / p) ((x + L) / p)).filter (fun n => n = 1 ∨ p ≤ n.minFac)
    have map : T.image (fun n => n * p) = I.filter (fun m => m.minFac = p) := by
      ext m
      constructor
      · intro hm
        obtain ⟨n, h, rfl⟩ := mem_image.mp hm
        obtain ⟨h₁, h₂⟩ := mem_filter.mp h
        obtain ⟨lo, hi⟩ := mem_Ioc.mp h₁
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul prime.pos).mp lo,
          (Nat.le_div_iff_mul_le prime.pos).mp hi⟩, (cofactor p n prime (Nat.zero_lt_of_lt lo)).mpr h₂⟩
      · intro hm
        obtain ⟨h₁, h₂⟩ := mem_filter.mp hm
        have dv : p ∣ m := h₂ ▸ Nat.minFac_dvd m
        obtain ⟨n, eq⟩ := dv
        rw [mul_comm] at eq
        subst m
        obtain ⟨lo, hi⟩ := mem_Ioc.mp h₁
        have h := (Nat.div_lt_iff_lt_mul prime.pos).mpr lo
        exact mem_image.mpr ⟨n, mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,
          (Nat.le_div_iff_mul_le prime.pos).mpr hi⟩, (cofactor p n prime (Nat.zero_lt_of_lt h)).mp h₂⟩, rfl⟩
    have inj : Function.Injective (fun n : ℕ => n * p) :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_right prime.pos h
    rw [← map, card_image_of_injective _ inj]
  have part : (I.filter fun m => m.minFac ∈ P) = I.filter (fun m => ¬ z < m.minFac) := by
    ext m
    simp only [mem_filter]
    refine and_congr_right fun hm => ?_
    have prime := Nat.minFac_prime (show m ≠ 1 by have := (mem_Ioc.mp hm).1; omega)
    simp [P, prime, prime.pos]
  rw [sum_congr (s₁ := P) rfl fiber, sum_card_fiberwise_eq_card_filter I P Nat.minFac,
    part, card_filter_add_card_filter_not]
  simp

