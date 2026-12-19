import OMAReductions.R_OeisA91591_conjecture_R1

/-!
# A truncated prime sieve with an explicit geometric error

Put h = n + 1. Sieve the candidate pairs only by primes less than h − w.
If w² ≤ n, every composite surviving endpoint has the form h² − j²,
with 1 ≤ j ≤ w and both h − j and h + j prime. Each such j can spoil
at most one pair. The truncation used in main is w = floor(sqrt(n) / 6).
-/

namespace OMA.R_OeisA91591_conjecture_R1_H2_R2

open Finset

/-- Lower estimate for an alternating sum of simultaneous congruence counts. -/
def H1 : Prop :=
  ∀ n : ℕ, 400 < n →
    let h := n + 1
    let w := n.sqrt / 6
    let P := (range (h - w)).filter Nat.Prime
    let I := Ioo (n^2) (h^2 - 2)
    (↑(w / 2) : ℤ) < ∑ S ∈ P.powerset, (-1 : ℤ)^S.card *
      ((I.filter fun p => ∀ q ∈ S, q ∣ p * (p+2)).card : ℤ)

/-- An upper estimate for short symmetric prime decompositions of 2h. -/
def H2 : Prop :=
  ∀ h w : ℕ, 3 ≤ w → w + 3 < h →
    ((Icc 1 w).filter fun j => (h-j).Prime ∧ (h+j).Prime).card ≤ w/2

theorem sieve_count (I P : Finset ℕ) :
    (∑ S ∈ P.powerset, (-1 : ℤ)^S.card *
      ((I.filter fun p => ∀ q ∈ S, q ∣ p*(p+2)).card : ℤ)) =
    ((I.filter fun p => (P.filter fun q => q ∣ p*(p+2)) = ∅).card : ℤ) := by
  simp only [natCast_card_filter, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro p _
  rw [← sum_filter]
  have hs : (P.powerset.filter fun S => ∀ q ∈ S, q ∣ p*(p+2)) =
      (P.filter fun q => q ∣ p*(p+2)).powerset := by
    ext S
    simp only [mem_filter, mem_powerset, subset_iff]
    grind
  rw [hs, sum_powerset_neg_one_pow_card]

theorem sieve_test {p z : ℕ} (hp : 1 < p) :
    (((range z).filter Nat.Prime).filter fun q => q ∣ p*(p+2)) = ∅ ↔
    z ≤ p.minFac ∧ z ≤ (p+2).minFac := by
  rw [filter_eq_empty_iff]
  constructor
  · intro h
    constructor
    · by_contra! he
      exact @h p.minFac (mem_filter.mpr ⟨mem_range.mpr he, Nat.minFac_prime (by omega)⟩)
        (dvd_mul_of_dvd_left (Nat.minFac_dvd _) _)
    · by_contra! he
      exact @h (p+2).minFac (mem_filter.mpr ⟨mem_range.mpr he, Nat.minFac_prime (by omega)⟩)
        (dvd_mul_of_dvd_right (Nat.minFac_dvd _) _)
  · rintro ⟨h₁,h₂⟩ q hq hd
    obtain ⟨hq, hprime⟩ := mem_filter.mp hq
    have hlt := mem_range.mp hq
    rcases hprime.dvd_mul.mp hd with h | h
    · exact (not_lt.mpr (h₁.trans (Nat.minFac_le_of_dvd hprime.two_le h))) hlt
    · exact (not_lt.mpr (h₂.trans (Nat.minFac_le_of_dvd hprime.two_le h))) hlt

/-- A surviving composite must be the product of a symmetric prime pair. -/
theorem symmetric {n m w : ℕ} (hw : w^2 ≤ n) (hcut : w+3 < n+1)
    (hlo : n^2 < m) (hhi : m < (n+1)^2)
    (hrough : n+1-w ≤ m.minFac) (hcomp : ¬ m.Prime) :
    ∃ j ∈ Icc 1 w, (n+1-j).Prime ∧ (n+1+j).Prime ∧ m + j^2 = (n+1)^2 := by
  let d := m.minFac
  have hmin : n+1-w ≤ d := hrough
  have hd : 3 < d := by omega
  have hm : 1 < m := by nlinarith
  have hdprime : d.Prime := Nat.minFac_prime (by omega)
  have hd2 : d^2 ≤ m := Nat.minFac_sq_le_self (by omega) hcomp
  have hdn : d ≤ n := by nlinarith
  obtain ⟨b, hb⟩ : d ∣ m := Nat.minFac_dvd m
  have hdb : d ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
    rw [← hb, ← pow_two]
    exact hd2
  have htwo : ¬2 ∣ b := by
    intro h
    have hbm : b ∣ m := ⟨d, by rw [hb, mul_comm]⟩
    exact (by omega : ¬ d ≤ 2) (Nat.minFac_le_of_dvd (by decide) (h.trans hbm))
  have hodd := hdprime.odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := hodd
  have hlow : 2*n < d+b := by
    by_contra! h
    nlinarith [sq_nonneg ((b:ℤ) - d), Nat.mul_le_mul h h]
  have hhigh : d+b < 2*(n+1)+2 := by
    by_contra! h
    have h1 : n+1 ≤ d+w := by omega
    have h2 := Nat.mul_le_mul_left d h
    have h3 : (n+1-d)^2 ≤ w^2 := Nat.pow_le_pow_left (by omega) _
    have h4 : n ≤ 2*d := by nlinarith [sq_nonneg ((w:ℤ)-1)]
    have h5 := Nat.sub_add_cancel (show d ≤ n+1 by omega)
    nlinarith [congrArg (fun z => z^2) h5, congrArg (fun z => z*d) h5]
  have hsum : d+b = 2*(n+1) := by omega
  have hbprime : b.Prime := by
    by_contra h
    have hbm : b ∣ m := ⟨d, by rw [hb, mul_comm]⟩
    have hh : d ≤ b.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (by omega : b ≠ 1)).two_le ((Nat.minFac_dvd _).trans hbm)
    have hs := (Nat.pow_le_pow_left hh 2).trans (Nat.minFac_sq_le_self (by omega) h)
    have h4 : n ≤ 2*d := by nlinarith [sq_nonneg ((w:ℤ)-1)]
    nlinarith
  let j := n+1-d
  have hj : n+1 = j+d := by unfold j; omega
  refine ⟨j, mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_, ?_⟩
  · rwa [show n+1-j = d by omega]
  · rwa [show n+1+j = b by omega]
  · rw [hb, show b = j+j+d by omega, hj]
    ring

/-- All candidate starts are 2 modulo 3. Thus one spoiled endpoint never
needs to account for two different candidate pairs. -/
theorem residue {p z : ℕ} (hz : 3 < z) (hp : z ≤ p.minFac)
    (hq : z ≤ (p+2).minFac) : p % 3 = 2 := by
  have h₁ : ¬3 ∣ p := fun h => (not_lt.mpr (hp.trans (Nat.minFac_le_of_dvd (by decide) h))) hz
  have h₂ : ¬3 ∣ p+2 := fun h => (not_lt.mpr (hq.trans (Nat.minFac_le_of_dvd (by decide) h))) hz
  omega

/-- Uniform error bound for all truncations with w² ≤ n. -/
theorem sandwich {n w : ℕ} (hw : w^2 ≤ n) (hcut : w+3 < n+1) :
    let h := n+1
    let P := (range (h-w)).filter Nat.Prime
    let I := Ioo (n^2) (h^2-2)
    let R := ∑ S ∈ P.powerset, (-1 : ℤ)^S.card *
      ((I.filter fun p => ∀ q ∈ S, q ∣ p*(p+2)).card : ℤ)
    let J := (Icc 1 w).filter fun j => (h-j).Prime ∧ (h+j).Prime
    (OeisA91591.a n : ℤ) ≤ R ∧ R ≤ OeisA91591.a n + (J.card : ℤ) := by
  intro h P I R J
  let A := (Ioo (n^2) (h^2)).filter fun p =>
    p.Prime ∧ (p+2).Prime ∧ p+2 < h^2
  let B := I.filter fun p => (P.filter fun q => q ∣ p*(p+2)) = ∅
  have hnum : R = (B.card : ℤ) := sieve_count I P
  have hn : 3 ≤ n := by omega
  have hsq : n+1 ≤ n^2 := by nlinarith
  have hAB : A ⊆ B := by
    intro p hp
    obtain ⟨hi, hp, hq, hi'⟩ := mem_filter.mp hp
    obtain ⟨hl, _⟩ := mem_Ioo.mp hi
    refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨hl, by omega⟩, ?_⟩
    apply (sieve_test (z:=h-w) (p:=p) (by omega)).mpr
    rw [hp.minFac_eq, hq.minFac_eq]
    unfold h
    omega
  let start := fun j : ℕ =>
    if (h^2 - j^2) % 3 = 2 then h^2 - j^2 else h^2 - j^2 - 2
  have hBA : B ⊆ A ∪ J.image start := by
    intro p hp
    obtain ⟨hi, hp⟩ := mem_filter.mp hp
    obtain ⟨hl, hu⟩ := mem_Ioo.mp hi
    obtain ⟨hf, hg⟩ := (sieve_test (z:=h-w) (p:=p) (by omega)).mp hp
    have hh : p + 2 < h^2 := by omega
    have hz : p % 3 = 2 := residue (by unfold h; omega) hf hg
    by_cases good : p.Prime ∧ (p+2).Prime
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_Ioo.mpr ⟨hl, by omega⟩, good.1, good.2, hh⟩)
    apply mem_union_right
    by_cases hp' : p.Prime
    · have hq : ¬ (p+2).Prime := fun ht => good ⟨hp',ht⟩
      obtain ⟨j,hj,hj₁,hj₂,he⟩ := symmetric hw hcut (by omega) hh hg hq
      refine mem_image.mpr ⟨j, mem_filter.mpr ⟨hj,hj₁,hj₂⟩, ?_⟩
      change p+2 + j^2 = h^2 at he
      unfold start
      split <;> omega
    · obtain ⟨j,hj,hj₁,hj₂,he⟩ := symmetric hw hcut hl (by omega : p < h^2) hf hp'
      refine mem_image.mpr ⟨j, mem_filter.mpr ⟨hj,hj₁,hj₂⟩, ?_⟩
      change p + j^2 = h^2 at he
      unfold start
      split <;> omega
  have hcard := (card_le_card hBA).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  rw [hnum]
  change (A.card : ℤ) ≤ B.card ∧ (B.card : ℤ) ≤ A.card + (J.card : ℤ)
  exact_mod_cast And.intro (card_le_card hAB) hcard

theorem main : H1 → H2 → OMA.R_OeisA91591_conjecture_R1.H2 := by
  intro h1 h2 n hn
  let w := n.sqrt / 6
  have hw : w^2 ≤ n := (Nat.pow_le_pow_left (Nat.div_le_self _ 6) 2).trans (Nat.sqrt_le' n)
  have hw3 : 3 ≤ w := by
    have : 20 ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
    unfold w
    omega
  have hcut : w+3 < n+1 := by nlinarith
  have herr := (sandwich hw hcut).2
  have hu := h2 (n+1) w hw3 hcut
  have hl := h1 n hn
  unfold w at herr hu
  omega

end OMA.R_OeisA91591_conjecture_R1_H2_R2

