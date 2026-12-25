import OMAReductions.R_Erdos681_erdos_681_R2_H2_R1_H2_R1

-- Credit: @ihor-sokoliuk

/-! # A parity-sensitive sieve with overlap correction

For any family of even shifts in [12,H], a prime q > z ≥ 2 can divide
at most one of the shifted terms when H ≤ 2z+12. The factor count on
each shift is exact, so a term with several distinct intermediate prime
factors does not incur several losses. -/

open Finset

namespace OMA.EvenShiftCount

def survivors (p H z : ℕ) : Finset ℕ :=
  (Icc 12 H).filter fun h => h % 2 = 0 ∧ (p+h).Coprime z.factorial

def factors (p z h : ℕ) : Finset ℕ :=
  (p+h).primeFactors.filter fun q => z < q ∧ q ≤ (h+1)^2

lemma mem_survivors {p H z h : ℕ} :
    h ∈ survivors p H z ↔ 12 ≤ h ∧ h ≤ H ∧ h % 2 = 0 ∧ (p+h).Coprime z.factorial := by
  simp only [survivors, mem_filter, mem_Icc, and_assoc]

lemma mem_factors {p z h q : ℕ} :
    q ∈ factors p z h ↔ q.Prime ∧ q ∣ p+h ∧ p+h ≠ 0 ∧ z < q ∧ q ≤ (h+1)^2 := by
  simp only [factors, mem_filter, Nat.mem_primeFactors, and_assoc]

lemma separation {p i j q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hi : i % 2 = 0) (hj : j % 2 = 0) (hij : i < j)
    (di : q ∣ p+i) (dj : q ∣ p+j) : i+2*q ≤ j := by
  have he : 2 ∣ j-i := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hj) (Nat.dvd_of_mod_eq_zero hi)
  have hd : q ∣ j-i := by
    rw [show j-i = p+j-(p+i) by omega]
    exact Nat.dvd_sub dj di
  have hc : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr hq2.ne
  have bound := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) (hc.mul_dvd_of_dvd_of_dvd he hd)
  omega

lemma disjoint_factors {p H z : ℕ} (hz : 2 ≤ z) (hw : H ≤ 2*z+12) :
    (survivors p H z : Set ℕ).PairwiseDisjoint (factors p z) := by
  intro i hi j hj hne
  refine Finset.disjoint_left.mpr ?_
  intro q hqi hqj
  obtain ⟨hi1, hi2, hei, _⟩ := mem_survivors.mp hi
  obtain ⟨hj1, hj2, hej, _⟩ := mem_survivors.mp hj
  obtain ⟨hq, di, _, hl, _⟩ := mem_factors.mp hqi
  have dj := (mem_factors.mp hqj).2.1
  rcases lt_or_gt_of_ne hne with h | h
  · have := separation hq (by omega) hei hej h di dj
    omega
  · have := separation hq (by omega) hej hei h dj di
    omega

/-- Identify the union with primes of the actual survivor product, using
the local threshold rather than the right-endpoint threshold. -/
lemma union_eq (p z : ℕ) (S : Finset ℕ) (hp : 0 < p) :
    S.biUnion (factors p z) =
      (∏ h ∈ S, (p+h)).primeFactors.filter fun q =>
        z < q ∧ ∃ h ∈ S, q ∣ p+h ∧ q ≤ (h+1)^2 := by
  ext q
  rw [mem_biUnion, mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨h, hs, hq⟩
    obtain ⟨hq, hd, _, hz, ht⟩ := mem_factors.mp hq
    have hprod := hd.trans (Finset.dvd_prod_of_mem (fun i => p+i) hs)
    have ne : (∏ h ∈ S, (p+h)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => by omega)
    exact ⟨⟨hq, hprod, ne⟩, hz, h, hs, hd, ht⟩
  · rintro ⟨⟨hq, _, _⟩, hz, h, hs, hd, ht⟩
    exact ⟨h, hs, mem_factors.mpr ⟨hq, hd, by omega, hz, ht⟩⟩

lemma empty_iff {p H z h : ℕ} (hh : h ∈ survivors p H z) :
    factors p z h = ∅ ↔ (h+1)^2 < (p+h).minFac := by
  obtain ⟨hl, _, _, hc⟩ := mem_survivors.mp hh
  constructor
  · intro he
    by_contra! hbad
    have hlow := (Nat.coprime_factorial_iff (by omega : p+h ≠ 1)).mp hc
    have hit : (p+h).minFac ∈ factors p z h := mem_factors.mpr
      ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega, hlow, hbad⟩
    simp [he] at hit
  · intro hgt
    apply Finset.eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨prime, hd, _, _, ht⟩ := mem_factors.mp hq
    exact (not_lt.mpr (Nat.minFac_le_of_dvd prime.two_le hd)) (ht.trans_lt hgt)


lemma prime_count {p H z : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hh : 12 ≤ H) (hzp : z < p) :
    ((survivors p H z).filter fun h => (p+h).Prime).card =
      Nat.primeCounting (p+H) - Nat.primeCounting (p+11) := by
  let C := (survivors p H z).filter fun h => (p+h).Prime
  have eq : C.image (fun h => p+h) = Nat.primesLE (p+H) \ Nat.primesLE (p+11) := by
    ext n
    rw [mem_image, mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    constructor
    · rintro ⟨h, hm, rfl⟩
      obtain ⟨hs, pr⟩ := mem_filter.mp hm
      obtain ⟨h1, h2, _, _⟩ := mem_survivors.mp hs
      exact ⟨⟨by omega, pr⟩, fun e => by have := e.1; omega⟩
    · rintro ⟨⟨hhi, pr⟩, hlo⟩
      have lo : p+11 < n := lt_of_not_ge (fun e => hlo ⟨e, pr⟩)
      have hn : p+(n-p) = n := by omega
      obtain ⟨a, ha⟩ := hp.odd_of_ne_two hp2.ne'
      obtain ⟨b, hb⟩ := pr.odd_of_ne_two (by omega)
      refine ⟨n-p, mem_filter.mpr ⟨mem_survivors.mpr ⟨by omega, by omega, by omega, ?_⟩, ?_⟩, hn⟩
      · rw [hn]
        exact pr.coprime_factorial_of_lt (by omega)
      · rwa [hn]
  have inc : Nat.primesLE (p+11) ⊆ Nat.primesLE (p+H) := by
    intro n hn
    obtain ⟨hl, pr⟩ := Nat.mem_primesLE.mp hn
    exact Nat.mem_primesLE.mpr ⟨by omega, pr⟩
  change C.card = _
  have hinj : Function.Injective (fun h : ℕ => p+h) := fun _ _ h => Nat.add_left_cancel h
  rw [← Finset.card_image_of_injective C hinj, eq, Finset.card_sdiff_of_subset inc,
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

lemma accounting (p H z : ℕ) (hbig : (H+1)^2 < p) (hz : 2 ≤ z) (hw : H ≤ 2*z+12) :
    let S := survivors p H z
    (S.filter fun h => ¬ (p+h).Prime ∧ (h+1)^2 < (p+h).minFac).card +
        (S.filter fun h => (p+h).Prime).card + (S.biUnion (factors p z)).card =
      S.card + ∑ h ∈ S, ((factors p z h).card - 1) := by
  dsimp only
  rw [Finset.card_biUnion (disjoint_factors hz hw), Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hsum : (survivors p H z).card = ∑ _h ∈ survivors p H z, (1:ℕ) := by simp
  rw [hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro h hs
  have hH := (mem_survivors.mp hs).2.1
  have hlt : (h+1)^2 < p+h := (Nat.pow_le_pow_left (Nat.succ_le_succ hH) 2).trans_lt
    (hbig.trans_le (Nat.le_add_right p h))
  by_cases hpr : (p+h).Prime
  · have hgood : (h+1)^2 < (p+h).minFac := by rwa [hpr.minFac_eq]
    simp [hpr, (empty_iff hs).mpr hgood]
  by_cases hr : (h+1)^2 < (p+h).minFac
  · simp [hpr, hr, (empty_iff hs).mpr hr]
  · have hpos : 0 < (factors p z h).card := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr (mt (empty_iff hs).mp hr))
    simp [hpr, hr]
    omega

end OMA.EvenShiftCount

open OMA.EvenShiftCount

theorem OMA.solution : OMA.R_Erdos681_erdos_681_R2_H2_R1_H2_R1.H1 := by
  intro p H z hp hp2 hh hbig hz hw hzp
  have eq := accounting p H z hbig hz hw
  dsimp only at eq
  rw [prime_count hp hp2 hh hzp, union_eq p z _ hp.pos] at eq
  exact eq
