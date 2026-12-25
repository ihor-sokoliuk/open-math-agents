import OMAReductions.R_Erdos681_erdos_681_R2_H2_R1

-- Credit: @ihor-sokoliuk

/-! # Counting rough composites in a block of even shifts

We sieve by coprimality to z! and charge prime factors larger than z
up to the individual quadratic thresholds. An odd prime occurring at
two shifts divides half their difference. Thus H ≤ 2z+12 suffices for
disjointness. Several factors at one shift are counted just once by
subtracting the exact excess. -/

open Finset

namespace OMA.R_Erdos681_erdos_681_R2_H2_R1_H2_R1

/-- Exact count. Q consists of distinct eligible prime factors of the
shifted product, while d records their counts on individual shifts. -/
def H1 : Prop :=
  ∀ p H z : ℕ, p.Prime → 2 < p → 12 ≤ H → (H+1)^2 < p →
    2 ≤ z → H ≤ 2*z+12 → z < p →
    let S := (Icc 12 H).filter fun h => h % 2 = 0 ∧ (p+h).Coprime z.factorial
    let Q := (∏ h ∈ S, (p+h)).primeFactors.filter fun q =>
      z < q ∧ ∃ h ∈ S, q ∣ p+h ∧ q ≤ (h+1)^2
    let d := fun h : ℕ => ((p+h).primeFactors.filter fun q => z < q ∧ q ≤ (h+1)^2).card
    let P := Nat.primeCounting (p+H) - Nat.primeCounting (p+11)
    let G := S.filter fun h => ¬ (p+h).Prime ∧ (h+1)^2 < (p+h).minFac
    G.card + P + Q.card = S.card + ∑ h ∈ S, (d h - 1)

/-- A single endpoint must give a surplus for every cutoff in the
specified range. No rough-composite count occurs in this estimate. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime → p % 3 = 2 → 5 ∣ p + 2 →
    ((p + 6).Prime ∨ (p + 6).minFac ≤ 49) →
    ((p + 8).Prime ∨ (p + 8).minFac ≤ 81) →
    ∃ H : ℕ, 12 ≤ H ∧ (H+1)^2 < p ∧
    ∀ z : ℕ, 2 ≤ z → H ≤ 2*z+12 → z ≤ 2*H →
    let S := (Icc 12 H).filter fun h => h % 2 = 0 ∧ (p+h).Coprime z.factorial
    let Q := (∏ h ∈ S, (p+h)).primeFactors.filter fun q =>
      z < q ∧ ∃ h ∈ S, q ∣ p+h ∧ q ≤ (h+1)^2
    let d := fun h : ℕ => ((p+h).primeFactors.filter fun q => z < q ∧ q ≤ (h+1)^2).card
    let P := Nat.primeCounting (p+H) - Nat.primeCounting (p+11)
    P + Q.card < S.card + ∑ h ∈ S, (d h - 1)

lemma lower_bound (count : H1) (p H z : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hh : 12 ≤ H) (hbig : (H+1)^2 < p) (hz : 2 ≤ z) (hw : H ≤ 2*z+12) (hzp : z < p) :
    let S := (Icc 12 H).filter fun h => h % 2 = 0 ∧ (p+h).Coprime z.factorial
    let Q := (∏ h ∈ S, (p+h)).primeFactors.filter fun q =>
      z < q ∧ ∃ h ∈ S, q ∣ p+h ∧ q ≤ (h+1)^2
    let P := Nat.primeCounting (p+H) - Nat.primeCounting (p+11)
    let G := S.filter fun h => ¬ (p+h).Prime ∧ (h+1)^2 < (p+h).minFac
    S.card - (P + Q.card) ≤ G.card := by
  have eq := count p H z hp hp2 hh hbig hz hw hzp
  dsimp only at eq ⊢
  omega

lemma surplus_iff (count : H1) (p H z : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hh : 12 ≤ H) (hbig : (H+1)^2 < p) (hz : 2 ≤ z) (hw : H ≤ 2*z+12) (hzp : z < p) :
    let S := (Icc 12 H).filter fun h => h % 2 = 0 ∧ (p+h).Coprime z.factorial
    let Q := (∏ h ∈ S, (p+h)).primeFactors.filter fun q =>
      z < q ∧ ∃ h ∈ S, q ∣ p+h ∧ q ≤ (h+1)^2
    let d := fun h : ℕ => ((p+h).primeFactors.filter fun q => z < q ∧ q ≤ (h+1)^2).card
    let P := Nat.primeCounting (p+H) - Nat.primeCounting (p+11)
    let G := S.filter fun h => ¬ (p+h).Prime ∧ (h+1)^2 < (p+h).minFac
    P + Q.card < S.card + ∑ h ∈ S, (d h - 1) ↔ G.Nonempty := by
  have eq := count p H z hp hp2 hh hbig hz hw hzp
  dsimp only at eq ⊢
  rw [← Finset.card_pos]
  omega

/-- A good endpoint itself lies well inside the interval where a
shifted prime is larger than every quadratic threshold. -/
lemma endpoint {p h : ℕ} (hh : 12 ≤ h) (hc : (p+h).Composite)
    (hr : (h+1)^2 < (p+h).minFac) : (h+1)^2 < p := by
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < p+h) hc.2
  have hd := Nat.pow_lt_pow_left hr (by decide : 2 ≠ 0)
  have hl : h ≤ (h+1)^2 := by nlinarith
  have hg : (h+1)^2 + (h+1)^2 ≤ ((h+1)^2)^2 := by
    have h2 : 2 ≤ (h+1)^2 := by omega
    nlinarith
  omega

theorem necessary (count : H1) (orig : OMA.R_Erdos681_erdos_681_R2_H2_R1.H2) : H2 := by
  obtain ⟨B, hB⟩ := orig
  refine ⟨max B 2, ?_⟩
  intro p hb hp h3 h5 h6 h8
  obtain ⟨H, hh, he, hc, hr⟩ := hB p (by omega) hp h3 h5 h6 h8
  have hbig := endpoint hh hc hr
  refine ⟨H, hh, hbig, ?_⟩
  intro z hz hw hl
  have hz' : z < (H+1)^2 := by nlinarith
  apply (surplus_iff count p H z hp (by omega) hh hbig hz hw (hz'.trans hbig)).mpr
  exact ⟨H, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hh, le_rfl⟩, he,
    (Nat.coprime_factorial_iff (by omega)).mpr (hz'.trans hr)⟩, hc.2, hr⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos681_erdos_681_R2_H2_R1.H2 := by
  rintro count ⟨B, hB⟩
  refine ⟨max B 2, ?_⟩
  intro p hb hp h3 h5 h6 h8
  obtain ⟨H, hh, hbig, allCuts⟩ := hB p (by omega) hp h3 h5 h6 h8
  have hHp : H < p := by nlinarith
  have hit := (surplus_iff count p H H hp (by omega) hh hbig (by omega) (by omega) hHp).mp
    (allCuts H (by omega) (by omega) (by omega))
  obtain ⟨h, hmem⟩ := hit
  obtain ⟨hs, hnp, hr⟩ := mem_filter.mp hmem
  obtain ⟨hi, he, _⟩ := mem_filter.mp hs
  exact ⟨h, (mem_Icc.mp hi).1, he, ⟨by omega, hnp⟩, hr⟩

end OMA.R_Erdos681_erdos_681_R2_H2_R1_H2_R1
