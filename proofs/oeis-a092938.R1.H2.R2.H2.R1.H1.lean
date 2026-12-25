import OMAReductions.R_oeis_a092938_R1_H2_R2_H2_R1

-- Credit: @ihor-sokoliuk

/-! The composite survivors and the strictly ordered prime pairs are
in bijection by reflection. The remaining survivors have prime reflections. -/

open Finset OMA.R_oeis_a092938_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_oeis_a092938_R1_H2_R2_H2_R1.H1 := by
  intro q hq hm R S
  have good : R.filter (fun p => (2*q-p).Prime) =
      (range q).filter (fun p => p.Prime ∧ (2*q-p).Prime) := by
    ext p
    constructor
    · intro h
      obtain ⟨hr, hp⟩ := mem_filter.mp h
      obtain ⟨hlt, hpr, _⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨hlt, hpr, hp⟩
    · intro h
      obtain ⟨hlt, hpr, hp⟩ := mem_filter.mp h
      have hl := mem_range.mp hlt
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hlt, hpr, (residue_iff hq hl).mpr ?_⟩, hp⟩
      rw [hp.minFac_eq]
      have hle : q < 2*q-p := by omega
      exact hle.trans_le (by nlinarith)
  have bad : S.card = (R.filter (fun p => ¬ (2*q-p).Prime)).card := by
    apply card_bij (fun z _ => 2*q-z.1*z.2)
    · rintro ⟨d,e⟩ hz
      obtain ⟨hr, hd, he, hlt, _, hprod, hp⟩ := mem_filter.mp hz
      have hlo : q < d^2 := Nat.sqrt_lt'.mp
        (mem_Ioc.mp (mem_product.mp hr).1).1
      have hde : q < d*e := hlo.trans_le (by rw [pow_two]; exact Nat.mul_le_mul_left _ hlt.le)
      change d*e < 2*q at hprod
      have hl : 2*q-d*e < q := by omega
      have hs : 2*q-(2*q-d*e) = d*e := by omega
      refine mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_range.mpr hl, hp, (residue_iff hq hl).mpr ?_⟩, ?_⟩
      · rw [hs, product_min hd he hlt.le]
        exact hlo
      · change ¬ (2*q-(2*q-d*e)).Prime
        rw [hs]
        exact Nat.not_prime_mul hd.ne_one he.ne_one
    · rintro ⟨a,b⟩ hx ⟨d,e⟩ hy heq
      obtain ⟨_, ha, hb, hab, _, hx', _⟩ := mem_filter.mp hx
      obtain ⟨_, hd, he, hde, _, hy', _⟩ := mem_filter.mp hy
      exact product_unique ha hb hab.le hd he hde.le (by
        change a*b < 2*q at hx'
        change d*e < 2*q at hy'
        change 2*q-a*b = 2*q-d*e at heq
        omega)
    · intro p hp
      obtain ⟨hr, hc⟩ := mem_filter.mp hp
      obtain ⟨hlt, hpr, hs⟩ := mem_filter.mp hr
      have hl := mem_range.mp hlt
      have hu : 2*q-p < 2*q := by have := hpr.pos; omega
      have hrough := (residue_iff hq hl).mp hs
      obtain ⟨⟨d,e⟩, ⟨hd, he, hle, hlt', hprod⟩, _⟩ :=
        rough_pair (by omega : q < 2*q-p) hu hrough hc
      change 2*q-p = d*e at hprod
      change d ≤ e at hle
      change e < 2*d at hlt'
      have hstrict : d < e := lt_of_le_of_ne hle (by
        intro h
        subst e
        exact nonsquare hq hm hl hpr hd hprod)
      rw [hprod, product_min hd he hle] at hrough
      have hhi : d ≤ Nat.sqrt (2*q) := Nat.le_sqrt'.mpr (by
        rw [pow_two]
        exact (Nat.mul_le_mul_left _ hle).trans (by omega))
      have hback : 2*q-d*e = p := by omega
      refine ⟨(d,e), ?_, hback⟩
      refine mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Ioc.mpr ⟨Nat.sqrt_lt'.mpr hrough, hhi⟩, mem_range.mpr ?_⟩,
        hd, he, hstrict, hlt', ?_, ?_⟩
      · change e < 2 * Nat.sqrt (2*q)
        omega
      · change d*e < 2*q
        omega
      · exact hback.symm ▸ hpr
  have h := card_filter_add_card_filter_not (s := R) (fun p => (2*q-p).Prime)
  rw [good, ← bad, add_comm] at h
  exact h.symm
