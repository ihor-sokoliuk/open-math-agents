import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3_H2_R2

-- Credit: @ihor-sokoliuk
/-!
# The ordered fibers of multiplication have size two

No square belongs to this half interval. Prime divisibility forces one
factor to be the least prime divisor and the other its cofactor.
-/

open Finset

namespace OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3_H2_R2

theorem orientations {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (eq : p*q = m) :
    (p,q) = (m.minFac,m/m.minFac) ∨ (p,q) = (m/m.minFac,m.minFac) := by
  subst m
  have le : 2 ≤ p*q := hp.two_le.trans (Nat.le_mul_of_pos_right p hq.pos)
  have prime := Nat.minFac_prime (show p*q ≠ 1 by omega)
  rcases prime.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h|h
  · left
    rw [(Nat.prime_dvd_prime_iff_eq prime hp).mp h, Nat.mul_div_cancel_left _ hp.pos]
  right
  rw [(Nat.prime_dvd_prime_iff_eq prime hq).mp h, Nat.mul_div_cancel _ hq.pos]

theorem distinct {n p q : ℕ} (lo : n^2 < p*q) (hi : p*q ≤ n^2+n) : p ≠ q := by
  rintro rfl
  have h : n+1 ≤ p := by
    by_contra! h
    nlinarith [Nat.mul_le_mul (show p ≤ n by omega) (show p ≤ n by omega)]
  nlinarith [Nat.mul_le_mul h h]

end OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3_H2_R2

open OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3_H2_R2

theorem OMA.solution : OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3_H2_R2.H1 := by
  intro n hn S A T
  have maps (z : ℕ × ℕ) (hz : z ∈ T) : z.1*z.2 ∈ S := by
    rcases z with ⟨p,q⟩
    obtain ⟨ha,hb⟩ := mem_filter.mp hz
    obtain ⟨hp,hq⟩ := mem_product.mp ha
    obtain ⟨_,hp,pc⟩ := mem_filter.mp hp
    obtain ⟨_,hq,qc⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨mem_Ioc.mpr hb,?_⟩
    change n^2+n < (p*q).minFac^3 ∧ (p*q / (p*q).minFac).Prime
    rcases orientations hp hq rfl with h|h
    · obtain ⟨e,f⟩ := Prod.mk.inj h
      rw [← f,← e]
      exact ⟨pc,hq⟩
    obtain ⟨e,f⟩ := Prod.mk.inj h
    rw [← e,← f]
    exact ⟨qc,hp⟩
  have fibers (m : ℕ) (hm : m ∈ S) :
      (T.filter (fun z => z.1*z.2 = m)).card = 2 := by
    obtain ⟨h,rough,prime⟩ := mem_filter.mp hm
    obtain ⟨lo,hi⟩ := mem_Ioc.mp h
    let p := m.minFac
    let q := m/p
    have hp : p.Prime := Nat.minFac_prime (by nlinarith : m ≠ 1)
    have hq : q.Prime := prime
    have eq : p*q = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have pe : p ≤ m := (Nat.le_mul_of_pos_right p hq.pos).trans_eq eq
    have qe : q ≤ m := (Nat.le_mul_of_pos_left q hp.pos).trans_eq eq
    have ord : p ≤ q := Nat.minFac_le_of_dvd hq.two_le ⟨p,by rw [mul_comm]; exact eq.symm⟩
    have ap : p ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,pe.trans hi⟩,hp,rough⟩
    have aq : q ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,qe.trans hi⟩,hq,
      rough.trans_le (Nat.pow_le_pow_left ord 3)⟩
    have lo' : n^2 < p*q := lo.trans_eq eq.symm
    have hi' : p*q ≤ n^2+n := eq.le.trans hi
    have ne : (p,q) ≠ (q,p) := fun h => distinct lo' hi' (Prod.mk.inj h).1
    have descr : T.filter (fun z => z.1*z.2 = m) = {(p,q),(q,p)} := by
      ext z
      rw [mem_insert,mem_singleton]
      constructor
      · intro hz
        obtain ⟨ht,hz⟩ := mem_filter.mp hz
        obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp ht).1
        exact orientations (mem_filter.mp hu).2.1 (mem_filter.mp hv).2.1 hz
      rintro (rfl|rfl)
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ap,aq⟩,lo',hi'⟩,eq⟩
      have eq' : q*p = m := (mul_comm q p).trans eq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨aq,ap⟩,lo.trans_eq eq'.symm,
        eq'.le.trans hi⟩,eq'⟩
    rw [descr,card_pair ne]
  refine ⟨maps,fibers,?_⟩
  rw [card_eq_sum_card_fiberwise
    (show (T : Set (ℕ × ℕ)).MapsTo (fun z => z.1*z.2) S from fun _ h => maps _ h)]
  rw [sum_congr rfl fibers,sum_const,smul_eq_mul,mul_comm]
