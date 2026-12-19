import OMAReductions.R_oeis_a002620_R2

/-!
# A cube-root sieve for the left quarter-square interval

Numbers that survive sieving up to the cube root of the upper endpoint are
either primes or products of two primes straddling m. The decomposition below
counts the second group exactly by a sum of prime-counting differences.
-/

namespace OMA.R_oeis_a002620_R2_H1_R2

open Finset

/-- Lower bound on survivors after eliminating all divisors p with p³ ≤ H. -/
def H1 : Prop :=
  ∀ m : ℕ, 300 ≤ m →
    let H := m * m + m - 1
    m < ((Ioc (m*m) H).filter (fun n ↦ H < n.minFac ^ 3)).card * (Nat.log 2 m + 2)

/-- Upper bound on the prime pairs remaining after this sieve. -/
def H2 : Prop :=
  ∀ m : ℕ, 300 ≤ m →
    let H := m * m + m - 1
    (∑ p ∈ (range m).filter (fun p ↦ p.Prime ∧ H < p ^ 3),
      ((H / p).primeCounting - (m*m / p).primeCounting)) * (Nat.log 2 m + 2) ≤ m

theorem rough_composite (m n : ℕ) (hm : 2 ≤ m)
    (hn : m*m < n) (hu : n ≤ m*m+m-1) (hr : m*m+m-1 < n.minFac ^ 3)
    (hcomp : ¬ n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < m ∧ m < q ∧ m*m+m-1 < p^3 ∧ n = p*q := by
  let p := n.minFac
  let q := n / p
  have hn2 : 2 ≤ n := by nlinarith
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp2 := hp.two_le
  have he : n = p*q := (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
  have hle : p ≤ q := Nat.minFac_le_div (by omega) hcomp
  have huu : n < m*m+m := by omega
  have hpM : p ≤ m := by
    by_contra! hg
    have := Nat.mul_le_mul (show m+1 ≤ p by omega) (show m+1 ≤ q by omega)
    nlinarith only [this, huu, he, Nat.zero_le m]
  have hqM : m < q := by
    by_contra! h
    have := Nat.mul_le_mul hpM h
    omega
  have hpM' : p < m := by
    by_contra! h
    have := Nat.mul_le_mul h (show m+1 ≤ q by omega)
    nlinarith only [this, huu, he, show 0 < m by omega]
  have hq : q.Prime := by
    by_contra h
    have hh : p ≤ q.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
        ((Nat.minFac_dvd q).trans (by rw [he]; exact dvd_mul_left _ _))
    have hs : p^2 ≤ q := (Nat.pow_le_pow_left hh 2).trans
      (Nat.minFac_sq_le_self (by omega) h)
    have hbad : p^3 ≤ n := by rw [he, pow_succ' p 2]; exact Nat.mul_le_mul_left _ hs
    exact hr.not_ge (hbad.trans hu)
  exact ⟨p,q,hp,hq,hpM',hqM,hr,he⟩

theorem pair_minFac {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    (p*q).minFac = p := by
  have hu := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  have hge : 1 < p*q := one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le
  have hr := Nat.minFac_prime hge.ne'
  rcases hr.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp h
  · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp h
    omega

theorem quotient_interval (L H p q : ℕ) (hp : 0 < p) :
    q ∈ (H/p).primesLE \ (L/p).primesLE ↔ q.Prime ∧ L < p*q ∧ p*q ≤ H := by
  rw [mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE, Nat.le_div_iff_mul_le hp,
    Nat.le_div_iff_mul_le hp, Nat.mul_comm q p]
  constructor
  · rintro ⟨⟨hu, hq⟩, hn⟩
    exact ⟨hq, lt_of_not_ge (fun h ↦ hn ⟨h, hq⟩), hu⟩
  · rintro ⟨hq, hl, hu⟩
    exact ⟨⟨hu,hq⟩, fun h ↦ hl.not_ge h.1⟩

theorem sieve_identity (m : ℕ) (hm : 2 ≤ m) :
    let L := m*m
    let H := m*m+m-1
    ((Ioc L H).filter (fun n ↦ H < n.minFac ^ 3)).card =
      ((Ioc L H).filter Nat.Prime).card +
      ∑ p ∈ (range m).filter (fun p ↦ p.Prime ∧ H < p ^ 3),
        ((H/p).primeCounting - (L/p).primeCounting) := by
  intro L H
  let R := (Ioc L H).filter (fun n ↦ H < n.minFac ^ 3)
  let P := (range m).filter (fun p ↦ p.Prime ∧ H < p ^ 3)
  let S := (Ioc L H).filter Nat.Prime
  let Q := fun p : ℕ ↦ (H/p).primesLE \ (L/p).primesLE
  let F := fun p : ℕ ↦ (Q p).image (fun q ↦ p*q)
  have desc (p : ℕ) (hp : p ∈ P) (n : ℕ) (hn : n ∈ F p) :
      n ∈ R ∧ n.minFac = p ∧ ¬ n.Prime := by
    obtain ⟨hpm, hp', hpc⟩ := mem_filter.mp hp
    have hlt := mem_range.mp hpm
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hn
    obtain ⟨hq', hlo, hhi⟩ := (quotient_interval L H p q hp'.pos).mp hq
    have hmq : m < q := by
      by_contra! h
      exact hlo.not_ge (Nat.mul_le_mul hlt.le h)
    have he := pair_minFac hp' hq' (hlt.trans hmq)
    refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩, by rwa [he]⟩, he, ?_⟩
    intro h
    have hpp : p < p*q := by simpa using Nat.mul_lt_mul_of_pos_left hq'.one_lt hp'.pos
    exact hpp.ne (he.symm.trans h.minFac_eq)
  have hR : R = S ∪ P.biUnion F := by
    ext n
    constructor
    · intro hn
      obtain ⟨hwin, hc⟩ := mem_filter.mp hn
      obtain ⟨hl, hu⟩ := mem_Ioc.mp hwin
      by_cases h : n.Prime
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hwin,h⟩))
      obtain ⟨p,q,hp,hq,hpm,_,hpc,he⟩ := rough_composite m n hm hl hu hc h
      refine mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨p,
        mem_filter.mpr ⟨mem_range.mpr hpm,hp,hpc⟩, mem_image.mpr ⟨q,?_,he.symm⟩⟩))
      exact (quotient_interval L H p q hp.pos).mpr ⟨hq,he ▸ hl,he ▸ hu⟩
    · intro hn
      rcases mem_union.mp hn with hs | hf
      · obtain ⟨hw,hp⟩ := mem_filter.mp hs
        refine mem_filter.mpr ⟨hw, ?_⟩
        rw [hp.minFac_eq]
        have hlo : m*m < n := (mem_Ioc.mp hw).1
        have hmn : m < n := by nlinarith
        have h1 : H < n^2 := by
          have hlt : m*m+m < n^2 := by nlinarith
          unfold H
          omega
        exact h1.trans_le (Nat.pow_le_pow_right hp.pos (by decide))
      · obtain ⟨p,hp,hpn⟩ := mem_biUnion.mp hf
        exact (desc p hp _ hpn).1
  have hdis : Disjoint S (P.biUnion F) := by
    apply disjoint_left.mpr
    intro n hs hf
    obtain ⟨p,hp,hpn⟩ := mem_biUnion.mp hf
    exact (desc p hp _ hpn).2.2 (mem_filter.mp hs).2
  have hpair : (P : Set ℕ).PairwiseDisjoint F := by
    intro p hp r hr hne
    apply disjoint_left.mpr
    intro n hn hn'
    exact hne ((desc p hp n hn).2.1.symm.trans (desc r hr n hn').2.1)
  change R.card = S.card + ∑ p ∈ P, ((H/p).primeCounting - (L/p).primeCounting)
  rw [hR, card_union_of_disjoint hdis, card_biUnion hpair]
  congr 1
  refine sum_congr rfl ?_
  intro p hp
  have hp' := (mem_filter.mp hp).2.1
  have hsub : (L/p).primesLE ⊆ (H/p).primesLE := by
    intro q hq
    obtain ⟨hql,hqp⟩ := Nat.mem_primesLE.mp hq
    exact Nat.mem_primesLE.mpr ⟨hql.trans (Nat.div_le_div_right (by unfold H L; omega)), hqp⟩
  unfold F Q
  rw [card_image_of_injective _ (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp'.pos h),
    card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

theorem main : H1 → H2 → OMA.R_oeis_a002620_R2.H1 := by
  intro h1 h2 m hm
  have hl := h1 m hm
  have hu := h2 m hm
  dsimp only at hl hu
  rw [sieve_identity m (by omega)] at hl
  have hp : 0 < ((Ioc (m*m) (m*m+m-1)).filter Nat.Prime).card := by
    by_contra! h
    rw [show ((Ioc (m*m) (m*m+m-1)).filter Nat.Prime).card = 0 by omega, zero_add] at hl
    exact hl.not_ge hu
  obtain ⟨p,hp⟩ := card_pos.mp hp
  obtain ⟨hw,hp⟩ := mem_filter.mp hp
  obtain ⟨hl',hu'⟩ := mem_Ioc.mp hw
  exact ⟨p,hp,hl',by omega⟩

end OMA.R_oeis_a002620_R2_H1_R2

